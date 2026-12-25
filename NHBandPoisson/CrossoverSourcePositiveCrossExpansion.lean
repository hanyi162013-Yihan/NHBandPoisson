module

public import NHBandPoisson.GinibreSchurFrameSourceAlgebra
public import NHBandPoisson.SchurFlagFrameAction
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The ordered scalar/trace-zero positive cross term has a quadratic
expansion on bounded inverse-frame tubes. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "M" => Matrix I I ℂ

def crossoverRingFrameDifference (e : Equiv.Perm J) (F : J → M) (i : J) : M :=
  F (e i) - F i

def crossoverRingFrameDifferenceSum (e : Equiv.Perm J) (F : J → M) (i : J) : M :=
  crossoverRingFrameDifference e F (e.symm i) + crossoverRingFrameDifference e F i +
    crossoverRingFrameDifference e F (e i)

def crossoverRingFrameCrossQuadratic (e : Equiv.Perm J) (F : J → M) : M :=
  ∑ i, crossoverRingFrameDifference e F i * (F i)⁻¹ *
    crossoverRingFrameDifferenceSum e F i * (F i)⁻¹

omit [Fintype J] in
theorem frameMassThreePointAverage_next_sub_eq_frameDifferenceSum
    (e : Equiv.Perm J) (F : J → M) (i : J) :
    frameMassThreePointAverage e F (e i) - frameMassThreePointAverage e F i =
      (1 / 3 : ℂ) • crossoverRingFrameDifferenceSum e F i := by
  simp only [frameMassThreePointAverage, crossoverRingFrameDifferenceSum,
    crossoverRingFrameDifference, Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← smul_sub]
  congr 1
  abel

theorem crossoverRingFrameCross_exact (e : Equiv.Perm J) (F : J → M)
    (hS : ∀ i, IsUnit (frameMassThreePointAverage e F i).det) :
    let S := frameMassThreePointAverage e F
    (∑ i, F i * (S i)⁻¹) - (Fintype.card J : ℂ) • (1 : M) =
      -(1 / 9 : ℂ) • ∑ i, crossoverRingFrameDifference e F i * (S i)⁻¹ *
        crossoverRingFrameDifferenceSum e F i * (S (e i))⁻¹ := by
  intro S
  have hMean (i : J) : S i = (1 / 3 : ℂ) • (F i + F (e i) + F (e.symm i)) := by
    unfold S frameMassThreePointAverage
    congr 1
    abel
  rw [ginibreSchurFrame_sum_mul_inv_sub_eq F S e hS hMean, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hInv : (S i)⁻¹ - (S (e i))⁻¹ =
      (S i)⁻¹ * ((1 / 3 : ℂ) • crossoverRingFrameDifferenceSum e F i) * (S (e i))⁻¹ := by
    rw [Matrix.inv_sub_inv (iff_of_true
      ((Matrix.isUnit_iff_isUnit_det _).mpr (hS i)) ((Matrix.isUnit_iff_isUnit_det _).mpr (hS (e i))))]
    rw [frameMassThreePointAverage_next_sub_eq_frameDifferenceSum]
  rw [hInv, show F i - F (e i) = -crossoverRingFrameDifference e F i from (neg_sub _ _).symm]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_neg, smul_smul, Matrix.mul_assoc]
  norm_num

private theorem norm_crossoverSource_matrix_inverse_diff_le (A B : M) {D : ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hAi : ‖A⁻¹‖ ≤ D) (hBi : ‖B⁻¹‖ ≤ D) :
    ‖A⁻¹ - B⁻¹‖ ≤ D^2 * ‖A - B‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).mpr hA)
    ((Matrix.isUnit_iff_isUnit_det _).mpr hB))]
  have hD := (norm_nonneg A⁻¹).trans hAi
  calc
    _ ≤ ‖A⁻¹‖ * ‖B - A‖ * ‖B⁻¹‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ D * ‖B - A‖ * D := by gcongr
    _ = _ := by rw [norm_sub_rev]; ring

private theorem sum_norm_frameDifference_mul_norm_sum_le (e : Equiv.Perm J) (F : J → M) :
    (∑ i, ‖crossoverRingFrameDifference e F i‖ * ‖crossoverRingFrameDifferenceSum e F i‖) ≤
      3 * ∑ i, ‖crossoverRingFrameDifference e F i‖^2 := by
  let x (i : J) := ‖crossoverRingFrameDifference e F i‖
  have hShift : ∀ p : Equiv.Perm J, (∑ i, x (p i)^2) = ∑ i, x i^2 :=
    fun p ↦ Equiv.sum_comp p (fun i ↦ x i^2)
  calc
    _ ≤ ∑ i, x i * (x (e.symm i) + x i + x (e i)) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ∑ i, ((x i^2 + x (e.symm i)^2) / 2 + x i^2 + (x i^2 + x (e i)^2) / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith only [sq_nonneg (x i - x (e.symm i)), sq_nonneg (x i - x (e i))]
    _ = _ := by
      have hPart (p : Equiv.Perm J) : (∑ i, (x i^2 + x (p i)^2) / 2) = ∑ i, x i^2 := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_add_distrib, hShift p]
        ring
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hPart, hPart]
      ring

set_option maxHeartbeats 1300000 in
theorem norm_crossoverRingFrameCross_sub_quadratic_le
    (e : Equiv.Perm J) (F : J → M) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hF : ∀ i, IsUnit (F i).det) (hFi : ∀ i, ‖(F i)⁻¹‖ ≤ B)
    (hStep : ∀ i, ‖crossoverRingFrameDifference e F i‖ ≤ η)
    (hS : ∀ i, IsUnit (frameMassThreePointAverage e F i).det)
    (hSi : ∀ i, ‖(frameMassThreePointAverage e F i)⁻¹‖ ≤ B) :
    let S := frameMassThreePointAverage e F
    ‖((∑ i, F i * (S i)⁻¹) - (Fintype.card J : ℂ) • (1 : M)) +
      (1 / 9 : ℂ) • crossoverRingFrameCrossQuadratic e F‖ ≤
      B^3 * η * ∑ i, ‖crossoverRingFrameDifference e F i‖^2 := by
  intro S
  let d := crossoverRingFrameDifference e F
  let t := crossoverRingFrameDifferenceSum e F
  let A (i : J) := d i * (S i)⁻¹ * t i * (S (e i))⁻¹
  let C (i : J) := d i * (F i)⁻¹ * t i * (F i)⁻¹
  have hMean (i : J) : ‖S i - F i‖ ≤ η := by
    have hEq : S i - F i = (1 / 3 : ℂ) •
        ((F (e.symm i) - F i) + (F (e i) - F i)) := by
      unfold S frameMassThreePointAverage
      module
    have hPrev : ‖F (e.symm i) - F i‖ ≤ η := by
      rw [← norm_sub_rev]
      simpa only [crossoverRingFrameDifference, Equiv.apply_symm_apply] using hStep (e.symm i)
    rw [hEq, norm_smul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hPrev (hStep i)))
      (by norm_num)).trans ?_
    linarith only [hη]
  have hNext (i : J) : ‖S (e i) - F i‖ ≤ 2 * η :=
    (norm_sub_le_norm_sub_add_norm_sub _ (F (e i)) _).trans
      ((add_le_add (hMean (e i)) (hStep i)).trans_eq (by ring))
  have hDiff (i : J) : ‖(S i)⁻¹ - (F i)⁻¹‖ ≤ B^2 * η :=
    (norm_crossoverSource_matrix_inverse_diff_le _ _ (hS i) (hF i) (hSi i) (hFi i)).trans
      (mul_le_mul_of_nonneg_left (hMean i) (sq_nonneg _))
  have hDiffNext (i : J) : ‖(S (e i))⁻¹ - (F i)⁻¹‖ ≤ B^2 * (2 * η) :=
    (norm_crossoverSource_matrix_inverse_diff_le _ _ (hS (e i)) (hF i) (hSi (e i)) (hFi i)).trans
      (mul_le_mul_of_nonneg_left (hNext i) (sq_nonneg _))
  have hFour (R T U V : M) : ‖R * T * U * V‖ ≤ ‖R‖ * ‖T‖ * ‖U‖ * ‖V‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      (norm_nonneg _))
  have hLocal (i : J) : ‖C i - A i‖ ≤ (3 * B^3 * η) * (‖d i‖ * ‖t i‖) := by
    rw [norm_sub_rev, show A i - C i =
      d i * (S i)⁻¹ * t i * ((S (e i))⁻¹ - (F i)⁻¹) +
      d i * ((S i)⁻¹ - (F i)⁻¹) * t i * (F i)⁻¹ by unfold A C; noncomm_ring]
    have h₁ : ‖d i * (S i)⁻¹ * t i * ((S (e i))⁻¹ - (F i)⁻¹)‖ ≤
        ‖d i‖ * B * ‖t i‖ * (B^2 * (2 * η)) :=
      (hFour _ _ _ _).trans (by gcongr <;> first | exact hSi i | exact hDiffNext i)
    have h₂ : ‖d i * ((S i)⁻¹ - (F i)⁻¹) * t i * (F i)⁻¹‖ ≤
        ‖d i‖ * (B^2 * η) * ‖t i‖ * B :=
      (hFour _ _ _ _).trans (by gcongr <;> first | exact hFi i | exact hDiff i)
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [crossoverRingFrameCross_exact e F hS]
  change ‖(-(1 / 9 : ℂ)) • (∑ i, A i) + (1 / 9 : ℂ) • (∑ i, C i)‖ ≤ _
  rw [neg_smul, add_comm, ← sub_eq_add_neg, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    show ‖(1 / 9 : ℂ)‖ = (1 / 9 : ℝ) by norm_num]
  calc
    _ ≤ (1 / 9 : ℝ) * ∑ i, (3 * B^3 * η) * (‖d i‖ * ‖t i‖) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hLocal i))
        (by norm_num)
    _ ≤ (1 / 9 : ℝ) * ((3 * B^3 * η) * (3 * ∑ i, ‖d i‖^2)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_norm_frameDifference_mul_norm_sum_le e F)
          (by positivity)) (by norm_num)
    _ = _ := by ring

end NHBandPoisson
