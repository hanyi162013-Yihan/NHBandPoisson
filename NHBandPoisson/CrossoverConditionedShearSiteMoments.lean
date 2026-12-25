module

public import NHBandPoisson.GinibreFrameFullConditionedRow
public import NHBandPoisson.CrossoverFilteredGaussianMoment
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Every standardized real coordinate of the exact conditioned
shear row, including the closing site, has uniformly bounded moments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace NHBandPoisson

theorem integral_abs_pow_centered_gaussianReal_scaled (v : ℝ≥0) (s : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ |s * x| ^ p) (gaussianReal 0 v) ∧
      (∫ x, |s * x| ^ p ∂gaussianReal 0 v) =
        (|s| * Real.sqrt v) ^ p * crossoverStdGaussianAbsMoment p := by
  let a := Real.sqrt (v : ℝ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have haSq : (NNReal.mk (a ^ 2) (sq_nonneg _) : ℝ≥0) = v := by
    apply Subtype.ext
    exact Real.sq_sqrt v.2
  have hMap : (gaussianReal 0 1).map (fun x : ℝ ↦ a * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, haSq]
  have hA : Measurable (fun x : ℝ ↦ a * x) := by fun_prop
  have hF : Measurable (fun x : ℝ ↦ |s * x| ^ p) := by fun_prop
  have hEval (x : ℝ) : |s * (a * x)| ^ p = (|s| * a) ^ p * |x| ^ p := by
    rw [← mul_assoc, abs_mul, abs_mul, abs_of_nonneg ha, mul_pow]
  rw [← hMap, integrable_map_measure hF.aestronglyMeasurable hA.aemeasurable,
    integral_map hA.aemeasurable hF.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · change Integrable (fun x : ℝ ↦ |s * (a * x)| ^ p) (gaussianReal 0 1)
    simp_rw [hEval]
    exact (integrable_crossoverStdGaussianAbsMoment p).const_mul _
  · simp_rw [hEval, integral_const_mul]
    rfl

theorem integral_abs_pow_multivariateGaussian_coordinate_standardized_le {I : Type*}
    [Fintype I] [DecidableEq I] {K : Matrix I I ℝ} (hK : K.PosSemidef)
    (i : I) {W B : ℝ} (hW : 0 < W) (hDiag : K i i ≤ B / W) (p : ℕ) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) K
    Integrable (fun x ↦ |Real.sqrt W * x i| ^ p) μ ∧
      (∫ x, |Real.sqrt W * x i| ^ p ∂μ) ≤
        (Real.sqrt B) ^ p * crossoverStdGaussianAbsMoment p := by
  intro μ
  let v := (K i i).toNNReal
  have hM : MeasurePreserving (fun x : EuclideanSpace ℝ I ↦ x i) μ (gaussianReal 0 v) := by
    simpa only [PiLp.zero_apply] using
      (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I)) hK (i := i))
  obtain ⟨hI, hMean⟩ := integral_abs_pow_centered_gaussianReal_scaled v (Real.sqrt W) p
  have hFun : Measurable (fun z : ℝ ↦ |Real.sqrt W * z| ^ p) := by fun_prop
  have hBound : |Real.sqrt W| * Real.sqrt v ≤ Real.sqrt B := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), show (v : ℝ) = K i i from
      Real.coe_toNNReal _ hK.diag_nonneg, ← Real.sqrt_mul hW.le]
    apply Real.sqrt_le_sqrt
    linarith only [(le_div_iff₀ hW).mp hDiag]
  refine ⟨?_, ?_⟩
  · rw [← hM.map_eq] at hI
    exact hI.comp_measurable hM.measurable
  · rw [← integral_map hM.measurable.aemeasurable hFun.aestronglyMeasurable, hM.map_eq, hMean]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hBound p) (integral_nonneg fun _ ↦ by positivity)

theorem integral_abs_pow_ginibreFrameFullConditionedRowSiteReadout_le {n k : ℕ}
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k)
    (i : Fin (n + 1) × (Fin k × Fin 2)) (p : ℕ) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    let μ := ginibreFrameConditionedRowKernel K hK (a, x)
    let f (w : Fin n → Fin k → ℂ) := |Real.sqrt W * ginibreFrameFullConditionedRowSiteReadout a x w i| ^ p
    Integrable f μ ∧ (∫ w, f w ∂μ) ≤
      (Real.sqrt (3 / (2 * min (2 / 3 : ℝ) (2 * δ)))) ^ p * crossoverStdGaussianAbsMoment p := by
  intro K hK μ f
  obtain ⟨C, hC, hUpper, hLaw⟩ :=
    exists_map_ginibreFrameFullConditionedRowSiteReadout_covariance hq hδ hBulk hW a x
  let B := 3 / (2 * min (2 / 3 : ℝ) (2 * δ))
  have hDiag : C i i ≤ B / W := by
    have h := hUpper.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    refine (sub_nonneg.mp h).trans_eq ?_
    unfold B
    ring
  let F (z : EuclideanSpace ℝ (Fin (n + 1) × (Fin k × Fin 2))) := |Real.sqrt W * z i| ^ p
  let R := ginibreFrameFullConditionedRowSiteReadout a x
  have hR : Measurable R :=
    (euclideanCoordinateReadout _).continuous.measurable.comp
      (measurable_ginibreFrameFullConditionedRowReadout a x)
  have hF : Measurable F := by unfold F; fun_prop
  obtain ⟨hI, hMoment⟩ := integral_abs_pow_multivariateGaussian_coordinate_standardized_le hC i hW hDiag p
  change μ.map R = _ at hLaw
  change Integrable (F ∘ R) μ ∧ (∫ w, F (R w) ∂μ) ≤ _
  rw [← integrable_map_measure hF.aestronglyMeasurable hR.aemeasurable,
    ← integral_map hR.aemeasurable hF.aestronglyMeasurable, hLaw]
  exact ⟨hI, hMoment⟩

end NHBandPoisson
