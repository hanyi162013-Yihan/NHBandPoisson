module

public import NHBandPoisson.CrossoverCompactCoupledStepEnergy
public import NHBandPoisson.CrossoverCompactChartDecodedPath
public import NHBandPoisson.GinibreReconstructedAngularEnergy

/-! The energy of the physical angular increments is dominated by the
heat bridge energy on the retained positive likelihood. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem ginibreTotalStepEnergy_productExponential_le {k l : ℕ}
    (X : Fin (l+1) × (Fin k × Fin k) → ℝ) :
    ginibreTotalStepEnergy (ginibreProductExponential X) ≤
      (k:ℝ)^2*∑ i, ‖ginibreCyclicCoordinateMatrix X i‖^2 := by
  unfold ginibreTotalStepEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := ginibreAngularStepEnergy_hermitian_exponential_le
    (ginibreCyclicCoordinateMatrix X i) (isHermitian_ginibreCyclicCoordinateMatrix X i)
    (ginibreProductExponential X i) rfl
  exact h.trans (ginibreHilbertSchmidtSq_le_operator _)

theorem exists_crossoverSpatialAngularEnergyTransfer (k : ℕ) (hk : 0 < k)
    {ε b A : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) (hb' : b < 1) (hA : 0 < A)
    (ζ : G[k] → M[k])
    (hLog : ∀ u, ginibreAngularStepEnergy u < ε → ζ u = ginibreHermitianLogNear u.val) :
    ∃ e C : ℝ, 0 < e ∧ e ≤ ε ∧ 0 < C ∧
    ∀ {l : ℕ} (u : Fin (l+1) → G[k]) (X : Fin (l+1) × (Fin k × Fin k) → ℝ),
      (∀ i, ginibreAngularStepEnergy (u i) < e) →
      (∀ i, ‖ginibreCyclicCoordinateMatrix X i‖ ≤ A*ginibreGeometricMemory
        (finRotate (l+1)).symm b (fun j ↦ ‖ζ (u j)‖) i) →
      ginibreTotalStepEnergy (ginibreProductExponential X) ≤ C*ginibreTotalStepEnergy u := by
  have hkR : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨e,_,η,he,heε,_,_,_,hHerm,hLogη,hZero,_,hSize⟩ :=
    exists_ginibreClippedUnitaryLog_energy (k:=k) hε (div_pos Real.pi_pos hkR)
  let D := ((A/(1-b))*((k:ℝ)*(Real.pi/2)))^2
  refine ⟨e,(k:ℝ)^2*D,he,heε,by unfold D; positivity,?_⟩
  intro l u X hCut hMem
  have hEq (i : Fin (l+1)) : ζ (u i) = η (u i) :=
    (hLog _ ((hCut i).trans_le heε)).trans (hLogη _ (hCut i)).1.symm
  have h := sum_norm_sq_ginibreReconstructedAngular_le hk (finRotate (l+1)).symm
    hb hb' hA.le u η (ginibreCyclicCoordinateMatrix X)
    (fun y ↦ ⟨hHerm y,hSize y⟩) (fun y hy ↦ (hLogη y hy).2) hZero
    (fun i ↦ by simpa only [← hEq] using hMem i)
  exact (ginibreTotalStepEnergy_productExponential_le X).trans
    ((mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))).trans_eq (by unfold D; ring))

end NHBandPoisson
