module

public import NHBandPoisson.CrossoverCompactDefectSectorPrecision
public import NHBandPoisson.CrossoverPositiveDefectCompletion

/-! The fixed quadratic energy insertion separates into removed
Haar-step energies and retained Gaussian-coordinate squares. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

theorem sum_ginibreRingAngularGap_le_removed_energy_add_retained_sq {n k : ℕ}
    (D : Finset J[n]) (Y : J[n] → U[k]) (z : {i : J[n] // i ∉ D} → (Fin (k+1) × Fin (k+1) → ℝ))
    (h : ∀ i : {i : J[n] // i ∉ D},
      (ginibreRingAngularIncrement Y i).val = ginibreMatrixExponential
        (Complex.I • crossoverCompactFrobeniusCoordinates (k+1) (z i)))
    (hSize : ∀ i, ginibreHilbertSchmidtSq (crossoverCompactFrobeniusCoordinates (k+1) (z i)) ≤ Real.pi^2) :
    let u := crossoverPositiveDefectZeroExtend (k := k) D
      (fun i p => z i (ginibreHermitianRealIndex (k+1) p))
    ∑ i, ginibreRingAngularGap Y i ≤
      2*(∑ i ∈ D, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)) +
        2*(∑ p, (u p)^2) := by
  classical
  intro u
  rw [sum_ginibreRingAngularGap, ← Finset.sum_sdiff (Finset.subset_univ D), mul_add]
  rw [add_comm (2 * ∑ i ∈ Finset.univ \ D, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i))]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Fintype.sum_prod_type]
  have hSet : (∑ i ∈ Finset.univ \ D, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)) =
      ∑ i : {i : J[n] // i ∉ D}, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) :=
    Finset.sum_subtype (p := fun i => i ∉ D) (Finset.univ \ D) (fun i => by simp) _
  have hSq : (∑ i : J[n], ∑ p : K[k], (u (i,p))^2) =
      ∑ i : {i : J[n] // i ∉ D}, ∑ p : K[k], (z i (ginibreHermitianRealIndex (k+1) p))^2 := by
    let f (i : J[n]) := ∑ p : K[k], (u (i,p))^2
    have hBad : (∑ i ∈ D, f i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [f,u,crossoverPositiveDefectZeroExtend,hi]
    change (∑ i, f i) = _
    rw [← Finset.sum_sdiff (Finset.subset_univ D), hBad, add_zero,
      Finset.sum_subtype (p := fun i => i ∉ D) (Finset.univ \ D) (fun i => by simp)]
    exact Finset.sum_congr rfl fun i _ => by
      simp [f,u,crossoverPositiveDefectZeroExtend,i.property]
  rw [hSet,hSq]
  apply Finset.sum_le_sum
  intro i _
  let X := crossoverCompactFrobeniusCoordinates (k+1) (z i)
  have hX := isHermitian_crossoverCompactFrobeniusCoordinates (z i)
  have hEnergy := (ginibreAngularStepEnergy_hermitian_exponential_bounds X hX
    (ginibreRingAngularIncrement Y i) (h i) (hSize i)).2
  rw [ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates] at hEnergy
  exact hEnergy.trans_eq ((Equiv.sum_comp (ginibreHermitianRealIndex (k+1)) (fun p => (z i p)^2)).symm)

end NHBandPoisson
