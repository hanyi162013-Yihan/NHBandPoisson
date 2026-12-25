module

public import NHBandPoisson.OpenPathFlatPrecision
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! The difference of two homogeneous open Hessians is a sum of
quadratic corrections on neighboring increments. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

def openPathBulkPrecisionCorrection (p : ℝ × ℝ) : ℝ :=
  (p.1 + p.2) ^ 2 / 9 - (p.1 ^ 2 + p.2 ^ 2) / 6

theorem contDiff_openPathBulkPrecisionCorrection : ContDiff ℝ 1 openPathBulkPrecisionCorrection := by
  unfold openPathBulkPrecisionCorrection
  fun_prop

theorem norm_fderiv_openPathBulkPrecisionCorrection_le (p : ℝ × ℝ) :
    ‖fderiv ℝ openPathBulkPrecisionCorrection p‖ ≤ 2 * ‖p‖ := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R := ContinuousLinearMap.snd ℝ ℝ ℝ
  let D := (2 * (p.1 + p.2) / 9) • (L + R) - ((p.1 / 3) • L + (p.2 / 3) • R)
  have hD : HasFDerivAt openPathBulkPrecisionCorrection D p := by
    have hL : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) L p := L.hasFDerivAt
    have hR : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) R p := R.hasFDerivAt
    have h := (((hL.add hR).pow 2).const_smul (1 / 9 : ℝ)).sub
      ((((hL.pow 2).add (hR.pow 2))).const_smul (1 / 6 : ℝ))
    convert h using 1
    · funext x
      unfold openPathBulkPrecisionCorrection
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    · apply ContinuousLinearMap.ext
      intro x
      unfold D
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, show L x = x.1 from rfl,
        show R x = x.2 from rfl, Pi.add_apply, nsmul_eq_mul]
      norm_num
      ring
  rw [hD.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hP₀ : |p.1| ≤ ‖p‖ := le_max_left _ _
  have hP₁ : |p.2| ≤ ‖p‖ := le_max_right _ _
  have hX₀ : |x.1| ≤ ‖x‖ := le_max_left _ _
  have hX₁ : |x.2| ≤ ‖x‖ := le_max_right _ _
  have hpSum : |p.1 + p.2| ≤ 2 * ‖p‖ := (abs_add_le _ _).trans ((add_le_add hP₀ hP₁).trans_eq (by ring))
  have hxSum : |x.1 + x.2| ≤ 2 * ‖x‖ := (abs_add_le _ _).trans ((add_le_add hX₀ hX₁).trans_eq (by ring))
  have h₀ : |2 * (p.1 + p.2) / 9 * (x.1 + x.2)| ≤ (8 / 9) * (‖p‖ * ‖x‖) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpSum (by norm_num)) (by norm_num))
      hxSum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₁ : |p.1 / 3 * x.1 + p.2 / 3 * x.2| ≤ (2 / 3) * (‖p‖ * ‖x‖) := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h₀' := mul_le_mul (div_le_div_of_nonneg_right hP₀ (by norm_num : (0 : ℝ) ≤ 3))
      hX₀ (abs_nonneg _) (by positivity)
    have h₁' := mul_le_mul (div_le_div_of_nonneg_right hP₁ (by norm_num : (0 : ℝ) ≤ 3))
      hX₁ (abs_nonneg _) (by positivity)
    exact (add_le_add h₀' h₁').trans_eq (by ring)
  change |2 * (p.1 + p.2) / 9 * (x.1 + x.2) - (p.1 / 3 * x.1 + p.2 / 3 * x.2)| ≤ _
  exact ((abs_sub _ _).trans (add_le_add h₀ h₁)).trans (by nlinarith only [mul_nonneg (norm_nonneg p) (norm_nonneg x)])

theorem openPathFlatPrecision_half_quadratic_sub_eq {n : ℕ} (q r : ℝ) (x : Fin (n + 1) → ℝ) :
    (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2 - (x ⬝ᵥ (openPathFlatPrecision r n *ᵥ x)) / 2 =
      (q - r) * ∑ i : Fin n, openPathBulkPrecisionCorrection (-x i.castSucc, x i.succ) := by
  rw [openPathFlatPrecision_dotProduct, openPathFlatPrecision_dotProduct,
    quadraticOpenBulkPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct]
  simp only [openIncrementDifferenceMatrix_mulVec, openPathBulkPrecisionCorrection, neg_sq,
    neg_add_eq_sub, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  have h₁ := Fin.sum_univ_succ (fun i ↦ x i ^ 2)
  have h₂ := Fin.sum_univ_castSucc (fun i ↦ x i ^ 2)
  have hMultiplicity : x 0 ^ 2 + x (Fin.last n) ^ 2 +
      (∑ i : Fin n, x i.castSucc ^ 2) + (∑ i : Fin n, x i.succ ^ 2) = 2 * ∑ i, x i ^ 2 := by
    linarith only [h₁, h₂]
  linear_combination ((q - r) / 6) * hMultiplicity

end NHBandPoisson
