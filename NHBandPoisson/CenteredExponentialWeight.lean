module

public import NHBandPoisson.PositiveDensityMoments
public import NHBandPoisson.GaussianLipschitzExponentialMoment
public import Mathlib.MeasureTheory.Function.L2Space

/-! A centered exponential moment controls the (L^1) change of density. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem one_le_integral_exp_centered_of_bounded
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) :
    let m := ∫ x, F x ∂μ
    1 ≤ ∫ x, Real.exp (F x - m) ∂μ := by
  intro m
  let g (x : X) := F x - m
  have hI : Integrable F μ := integrable_of_measurable_abs_le hF hB
  have hGInt : Integrable g μ := hI.sub (integrable_const _)
  have hGMean : ∫ x, g x ∂μ = 0 := by
    unfold g m
    rw [integral_sub hI (integrable_const _)]
    simp
  have hExp : Integrable (fun x ↦ Real.exp (g x)) μ :=
    integrable_exp_of_measurable_abs_le (hF.sub_const m)
      (fun x ↦ (abs_sub _ _).trans (add_le_add_left (hB x) _))
  have h := integral_mono ((integrable_const (1 : ℝ)).add hGInt) hExp (fun x ↦ by simpa only [Pi.add_apply, add_comm] using Real.add_one_le_exp (g x))
  change (∫ x, 1 + g x ∂μ) ≤ _ at h
  rwa [integral_add (integrable_const _) hGInt, hGMean, add_zero, integral_const, probReal_univ, one_smul] at h

theorem integral_abs_exp_centered_sub_one_mul_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) {E : ℝ}
    (hE : let m := ∫ x, F x ∂μ
      (∫ x, Real.exp (2 * (F x - m)) ∂μ) ≤ E)
    {ψ : X → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hψ₂ : Integrable (fun x ↦ ψ x ^ 2) μ) :
    let m := ∫ x, F x ∂μ
    let e (x : X) := |Real.exp (F x - m) - 1|
    Integrable (fun x ↦ e x * ψ x) μ ∧
      (∫ x, e x * ψ x ∂μ) ≤ Real.sqrt (E - 1) * Real.sqrt (∫ x, ψ x ^ 2 ∂μ) := by
  intro m e
  let g (x : X) := F x - m
  let f (x : X) := Real.exp (g x) - 1
  have hG : Measurable g := hF.sub_const _
  have hgBound (x : X) : |g x| ≤ B + |m| := (abs_sub _ _).trans (add_le_add_left (hB x) _)
  have hExp : Integrable (fun x ↦ Real.exp (g x)) μ := integrable_exp_of_measurable_abs_le hG hgBound
  have hExp₂ : Integrable (fun x ↦ Real.exp (2 * g x)) μ :=
    integrable_exp_of_measurable_abs_le (hG.const_mul _) (fun x ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hgBound x) (by norm_num))
  have hLower := one_le_integral_exp_centered_of_bounded μ hF hB
  have hExpr (x : X) : f x ^ 2 = Real.exp (2 * g x) - 2 * Real.exp (g x) + 1 := by
    unfold f
    rw [two_mul (g x), Real.exp_add]
    ring
  have hExprI : Integrable (fun x ↦ Real.exp (2 * g x) - 2 * Real.exp (g x)) μ :=
    hExp₂.sub (hExp.const_mul 2)
  have hF₂ : Integrable (fun x ↦ f x ^ 2) μ := by
    simp_rw [hExpr]
    exact hExprI.add (integrable_const _)
  have hSq : (∫ x, f x ^ 2 ∂μ) ≤ E - 1 := by
    simp_rw [hExpr]
    rw [integral_add hExprI (integrable_const _), integral_sub hExp₂ (hExp.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith only [hE, hLower]
  have hFm : Measurable f := hG.exp.sub_const 1
  have hAbs₂ : Integrable (fun x ↦ e x ^ 2) μ := by
    change Integrable (fun x ↦ |f x| ^ 2) μ
    simpa only [sq_abs] using hF₂
  have hAbsM : Measurable e := by
    change Measurable (fun x ↦ |f x|)
    fun_prop
  have hAbsLp := (memLp_two_iff_integrable_sq hAbsM.aestronglyMeasurable).mpr hAbs₂
  have hψLp := (memLp_two_iff_integrable_sq hψ.aestronglyMeasurable).mpr hψ₂
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun x ↦ show 0 ≤ e x from abs_nonneg _) (ae_of_all μ hψ₀)
    (show MemLp e (ENNReal.ofReal 2) μ from by simpa using hAbsLp)
    (show MemLp ψ (ENNReal.ofReal 2) μ from by simpa using hψLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hSq' : (∫ x, e x ^ 2 ∂μ) ≤ E - 1 := by
    change (∫ x, |f x| ^ 2 ∂μ) ≤ E - 1
    simpa only [sq_abs] using hSq
  exact ⟨hAbsLp.integrable_mul hψLp,
    hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSq') (Real.sqrt_nonneg _))⟩

theorem integral_abs_exp_centered_sub_one_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) {E : ℝ}
    (hE : let m := ∫ x, F x ∂μ
      (∫ x, Real.exp (2 * (F x - m)) ∂μ) ≤ E) :
    let m := ∫ x, F x ∂μ
    (∫ x, |Real.exp (F x - m) - 1| ∂μ) ≤ Real.sqrt (E - 1) := by
  intro m
  have h := (integral_abs_exp_centered_sub_one_mul_le μ hF hB hE
    (ψ := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)
    (by simpa only [one_pow] using (integrable_const (1 : ℝ) (μ := μ)))).2
  simpa only [one_pow, mul_one, integral_const, probReal_univ, one_smul, Real.sqrt_one] using h

theorem normalizedPositiveDensityLaw_const_mul
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ]
    {f : X → ℝ} (hf : Measurable f) (hI : Integrable f μ) (hP : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 < c) :
    normalizedPositiveDensityLaw μ (fun x ↦ c * f x) (hf.const_mul c) (hI.const_mul c)
        (fun x ↦ mul_pos hc (hP x)) = normalizedPositiveDensityLaw μ f hf hI hP := by
  apply ProbabilityMeasure.toMeasure_injective
  change μ.withDensity (fun x ↦ ENNReal.ofReal ((c * f x) / ∫ y, c * f y ∂μ)) =
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x / ∫ y, f y ∂μ))
  rw [integral_const_mul]
  congr 1
  funext x
  rw [mul_div_mul_left _ _ hc.ne']

end NHBandPoisson
