module

public import NHBandPoisson.CrossoverSourceTraceZeroCross

/-! Replacing the two smoothed inverse masses by the site inverse
costs the sum of the local cubic Gram differences. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ} {J : Type*} [Fintype J]
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem source_norm_inv_sub_inv_le (X Y : M) {B : ℝ}
    (hX : IsUnit X.det) (hY : IsUnit Y.det) (hx : ‖X⁻¹‖ ≤ B) (hy : ‖Y⁻¹‖ ≤ B) :
    ‖X⁻¹-Y⁻¹‖ ≤ B^2*‖X-Y‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).mpr hX)
    ((Matrix.isUnit_iff_isUnit_det _).mpr hY))]
  calc
    _ ≤ ‖X⁻¹‖*‖Y-X‖*‖Y⁻¹‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ B*‖Y-X‖*B := by
      gcongr
      exact mul_nonneg ((norm_nonneg _).trans hx) (norm_nonneg _)
    _ = _ := by rw [norm_sub_rev]; ring

set_option maxHeartbeats 7800000 in
theorem norm_crossoverRingFrameCross_sub_quadratic_le_cubic (e : Equiv.Perm J) (F : J → M)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ i, IsUnit (F i).det) (hFi : ∀ i, ‖(F i)⁻¹‖ ≤ B)
    (hS : ∀ i, IsUnit (frameMassThreePointAverage e F i).det)
    (hSi : ∀ i, ‖(frameMassThreePointAverage e F i)⁻¹‖ ≤ B) :
    let S := frameMassThreePointAverage e F
    let d := crossoverRingFrameDifference e F
    let u (i : J) := ‖d i‖ + ‖d (e i)‖ + ‖d (e.symm i)‖
    ‖((∑ i, F i*(S i)⁻¹) - (Fintype.card J : ℂ) • (1:M)) +
      (1/9:ℂ) • crossoverRingFrameCrossQuadratic e F‖ ≤ B^3 * ∑ i, (u i)^3 := by
  intro S d u
  let t := crossoverRingFrameDifferenceSum e F
  have hS0 (i : J) : S i-F i = (1/3:ℂ) • (d i-d (e.symm i)) := by
    unfold S d frameMassThreePointAverage crossoverRingFrameDifference
    simp only [Equiv.apply_symm_apply]
    module
  have hS1 (i : J) : S (e i)-F i = (1/3:ℂ) • (2 • d i+d (e i)) := by
    unfold S d frameMassThreePointAverage crossoverRingFrameDifference
    simp only [Equiv.symm_apply_apply,two_smul]
    module
  have hU (i : J) : 0 ≤ u i := by unfold u; positivity
  have hD (i : J) : ‖d i‖ ≤ u i :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hT (i : J) : ‖t i‖ ≤ u i := by
    unfold t crossoverRingFrameDifferenceSum
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _)) le_rfl).trans_eq (by unfold u d; ring))
  have hSd (i : J) : ‖S i-F i‖ ≤ u i := by
    rw [hS0,norm_smul,show ‖(1/3:ℂ)‖ = 1/3 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_sub_le (d i) (d (e.symm i))) (by norm_num : 0 ≤ (1/3:ℝ))
    exact h.trans (by unfold u; linarith only [norm_nonneg (d i),norm_nonneg (d (e i)),norm_nonneg (d (e.symm i))])
  have hSe (i : J) : ‖S (e i)-F i‖ ≤ u i := by
    rw [hS1,norm_smul,show ‖(1/3:ℂ)‖ = 1/3 by norm_num,two_smul]
    have h := mul_le_mul_of_nonneg_left ((norm_add_le (d i+d i) (d (e i))).trans
      (add_le_add ((norm_add_le _ _)) le_rfl)) (by norm_num : 0 ≤ (1/3:ℝ))
    exact h.trans (by unfold u; linarith only [norm_nonneg (d i),norm_nonneg (d (e i)),norm_nonneg (d (e.symm i))])
  let A (i : J) := d i*(S i)⁻¹*t i*(S (e i))⁻¹
  let C (i : J) := d i*(F i)⁻¹*t i*(F i)⁻¹
  have hFour (P Q R T : M) : ‖P*Q*R*T‖ ≤ ‖P‖*‖Q‖*‖R‖*‖T‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
  have hLocal (i : J) : ‖C i-A i‖ ≤ 2*B^3*(u i)^3 := by
    have hI : ‖(F i)⁻¹-(S i)⁻¹‖ ≤ B^2*u i :=
      (source_norm_inv_sub_inv_le _ _ (hF i) (hS i) (hFi i) (hSi i)).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_rev (F i) (S i)).le.trans (hSd i)) (sq_nonneg _))
    have hE : ‖(F i)⁻¹-(S (e i))⁻¹‖ ≤ B^2*u i :=
      (source_norm_inv_sub_inv_le _ _ (hF i) (hS (e i)) (hFi i) (hSi (e i))).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_rev (F i) (S (e i))).le.trans (hSe i)) (sq_nonneg _))
    have hEq : C i-A i = d i*(F i)⁻¹*t i*((F i)⁻¹-(S (e i))⁻¹) +
        d i*((F i)⁻¹-(S i)⁻¹)*t i*(S (e i))⁻¹ := by unfold A C; noncomm_ring
    rw [hEq]
    have h₁ : ‖d i*(F i)⁻¹*t i*((F i)⁻¹-(S (e i))⁻¹)‖ ≤ u i*B*u i*(B^2*u i) :=
      (hFour _ _ _ _).trans (by gcongr <;> first | exact hD i | exact hFi i | exact hT i)
    have h₂ : ‖d i*((F i)⁻¹-(S i)⁻¹)*t i*(S (e i))⁻¹‖ ≤ u i*(B^2*u i)*u i*B :=
      (hFour _ _ _ _).trans (by gcongr <;> first | exact hD i | exact hT i | exact hSi (e i))
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [crossoverRingFrameCross_exact e F hS]
  change ‖(-(1/9:ℂ)) • (∑ i, A i) + (1/9:ℂ) • (∑ i, C i)‖ ≤ _
  rw [neg_smul,add_comm,← sub_eq_add_neg,← smul_sub,← Finset.sum_sub_distrib,norm_smul,
    show ‖(1/9:ℂ)‖ = 1/9 by norm_num]
  have hSum : ‖∑ i, (C i-A i)‖ ≤ 2*B^3*∑ i, (u i)^3 := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hLocal i)
  refine (mul_le_mul_of_nonneg_left hSum (by norm_num)).trans ?_
  have hP : 0 ≤ B^3 * ∑ i, (u i)^3 := mul_nonneg (pow_nonneg hB _) (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hU i) _)
  nlinarith only [hP]

end NHBandPoisson
