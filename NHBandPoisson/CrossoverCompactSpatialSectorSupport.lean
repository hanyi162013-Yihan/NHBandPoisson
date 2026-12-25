module

public import NHBandPoisson.CrossoverCompactAngularDefectMass

/-! Spatial radial failures may require additional compact pairs to be
weakened. The removed increments include the true angular failures,
while the chart and squared-coordinate estimates apply to the rest. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "F[" k "]" => Fin (k+1)
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ

theorem norm_sq_unitary_sub_le_angularStepEnergy {k : ℕ} (U V : U[k]) :
    ‖U.val - V.val‖^2 ≤ ginibreAngularStepEnergy (V⁻¹ * U) := by
  have h : (V⁻¹ * U).val - (1 : M[k]) = (V⁻¹).val * (U.val - V.val) := by
    rw [Matrix.mul_sub, show (V⁻¹).val * V.val = 1 from Unitary.star_mul_self_of_mem V.property]
    rfl
  have hNorm := l2_norm_le_sqrt_ginibreHilbertSchmidtSq ((V⁻¹ * U).val - 1)
  have hEq : ‖(V⁻¹ * U).val - (1 : M[k])‖ = ‖U.val - V.val‖ := by
    rw [h, CStarRing.norm_coe_unitary_mul]
  rw [hEq] at hNorm
  change ‖U.val - V.val‖ ≤ Real.sqrt (ginibreAngularStepEnergy (V⁻¹ * U)) at hNorm
  simpa only [Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)] using
    pow_le_pow_left₀ (norm_nonneg _) hNorm 2

theorem mem_crossoverCompactDamagedPairSet {n : ℕ} (D : Finset J[n]) (i : J[n]) :
    i ∈ crossoverCompactDamagedPairSet D ↔ (finRotate (n+1)).symm i ∈ D ∨ i ∈ D := by
  classical
  simp only [crossoverCompactDamagedPairSet, crossoverPositiveRegularEdges, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Finset.mem_filter]
  tauto

theorem crossoverCompactDamagedPairSet_mono {n : ℕ}
    {S T : Finset J[n]} (h : S ⊆ T) :
    crossoverCompactDamagedPairSet S ⊆ crossoverCompactDamagedPairSet T := by
  intro i hi
  rw [mem_crossoverCompactDamagedPairSet] at hi ⊢
  exact hi.imp (fun hp => h hp) (fun hq => h hq)

theorem angularStepEnergy_bounds_of_notMem_crossoverCompactDamagedPairSet {n k : ℕ}
    (Y : J[n] → U[k]) (q : ℝ) {D : Finset J[n]}
    (hD : crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y) ⊆ D)
    {i : J[n]} (hi : i ∉ crossoverCompactDamagedPairSet D) :
    ‖(Y ((finRotate (n+1)).symm i)).val - (Y i).val‖^2 < q ∧
      ‖(Y (finRotate (n+1) i)).val - (Y i).val‖^2 < q := by
  classical
  let p := (finRotate (n+1)).symm i
  let j := finRotate (n+1) i
  have hPrev : ginibreRingAngularIncrement Y p = (Y p)⁻¹ * Y i := by
    simp [ginibreRingAngularIncrement, p]
  have hNext : ginibreRingAngularIncrement Y i = (Y i)⁻¹ * Y j := rfl
  have hSmall (e : J[n]) (he : e ∉ D) : ginibreAngularStepEnergy (ginibreRingAngularIncrement Y e) < q := by
    apply lt_of_not_ge
    intro hn
    apply he
    apply hD
    simp [crossoverCompactAngularDefectSet, hn]
  have hp : p ∉ D := fun hp => hi ((mem_crossoverCompactDamagedPairSet D i).mpr (Or.inl hp))
  have hh : i ∉ D := fun hh => hi ((mem_crossoverCompactDamagedPairSet D i).mpr (Or.inr hh))
  constructor
  · rw [norm_sub_rev]
    exact (norm_sq_unitary_sub_le_angularStepEnergy (Y i) (Y p)).trans_lt (hPrev ▸ hSmall p hp)
  · exact (norm_sq_unitary_sub_le_angularStepEnergy (Y j) (Y i)).trans_lt (hNext ▸ hSmall i hh)

theorem crossoverAngularRadiusDefectSites_subset_crossoverCompactDamagedPairSet {n k : ℕ}
    (Y : J[n] → U[k]) {r : ℝ} (hr : 0 ≤ r) {D : Finset J[n]}
    (hD : crossoverCompactAngularDefectSet (r^2) (ginibreRingAngularIncrement Y) ⊆ D) :
    crossoverAngularRadiusDefectSites r Y ⊆ crossoverCompactDamagedPairSet D := by
  intro i hi
  by_contra hn
  obtain ⟨hPrev,hNext⟩ := angularStepEnergy_bounds_of_notMem_crossoverCompactDamagedPairSet Y _ hD hn
  obtain ⟨j,hj,hBad⟩ := (mem_crossoverAngularRadiusDefectSites r Y i).mp hi
  rcases ginibre_cyclicBlockDistance_le_one_cases i j hj with h | h | h
  · subst j
    simp only [sub_self, norm_zero, not_lt.mpr hr] at hBad
  · subst j
    rw [norm_sub_rev] at hBad
    exact (not_lt_of_ge (pow_le_pow_left₀ hr hBad.le 2)) hNext
  · subst j
    rw [norm_sub_rev] at hBad
    exact (not_lt_of_ge (pow_le_pow_left₀ hr hBad.le 2)) hPrev

end NHBandPoisson
