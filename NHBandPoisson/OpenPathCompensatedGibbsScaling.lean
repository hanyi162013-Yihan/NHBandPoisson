module

public import NHBandPoisson.OpenPathCompensatedGaussianLimit
public import NHBandPoisson.NormalizedPositiveDensityPushforward

/-! The compensated Gibbs law itself converges to the exact flat
Gaussian in total variation after scaling by the square root of the width. -/

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators

namespace NHBandPoisson

def openPathCompensatedGibbsDensity {n : ℕ} (q r W : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Real.exp (-W * openPathCompensatedEnergy q r x + H x)

theorem measurable_openPathCompensatedGibbsDensity {n : ℕ} (q r W : ℝ)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H) :
    Measurable (openPathCompensatedGibbsDensity q r W H) :=
  Real.measurable_exp.comp (((measurable_openPathCompensatedEnergy q r n).const_mul (-W)).add hH)

theorem integrable_openPathCompensatedGibbsDensity {n : ℕ} {q r W L : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hW : 1 ≤ W)
    (hGap : L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt W)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H)
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|) :
    Integrable (openPathCompensatedGibbsDensity q r W H) := by
  let C := openPathCoercivityConstant q
  have hC : 0 < C := openPathCoercivityConstant_pos hq'
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hs : 1 ≤ Real.sqrt W := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
  have hS : Real.sqrt W ≤ W := by
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg W)
    rw [one_mul, ← pow_two, Real.sq_sqrt hW₀] at h
    exact h
  have hGap' : L < W * C := by
    change L ≤ (C / 2) * Real.sqrt W at hGap
    have h := hGap.trans (mul_le_mul_of_nonneg_left hS (half_pos hC).le)
    nlinarith only [h, mul_pos hC (zero_lt_one.trans_le hW)]
  have hF : (∫⁻ x, openPathCompensatedGibbsWeight q r W H x) ≠ ∞ :=
    openPathCompensatedGibbsWeight_lintegral_ne_top hq hq' hr hr' hW₀
      (fun y ↦ (le_abs_self _).trans (hLip y)) hGap'
  exact (integrable_toReal_of_lintegral_ne_top
    (measurable_openPathCompensatedGibbsWeight q r W hH).aemeasurable hF).congr
    (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)

def openPathCompensatedGibbsProbabilityLaw {n : ℕ} (q r W : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
    (hI : Integrable (openPathCompensatedGibbsDensity q r W H)) : ProbabilityMeasure (Fin (n + 1) → ℝ) :=
  normalizedPositiveDensityLaw volume (openPathCompensatedGibbsDensity q r W H)
    (measurable_openPathCompensatedGibbsDensity q r W hH) hI (fun _ ↦ Real.exp_pos _)

theorem openPathCompensatedGibbsProbabilityLaw_map_scale {n : ℕ} (q r W : ℝ) (hW : 0 < W)
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
    (hI : Integrable (openPathCompensatedGibbsDensity q r W H))
    (hS : Integrable (scaledOpenPathCompensatedDensity q r W H)) :
    (openPathCompensatedGibbsProbabilityLaw q r W H hH hI).map (fun x i ↦ Real.sqrt W * x i) =
      scaledOpenPathCompensatedProbabilityLaw q r W H hH hS := by
  let X := Fin (n + 1) → ℝ
  let s := Real.sqrt W
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  let e : X ≃L[ℝ] X := (LinearEquiv.smulOfNeZero ℝ X s hs.ne').toContinuousLinearEquiv
  let M := (volume : Measure X).map e
  let _ : IsAddHaarMeasure M := e.isAddHaarMeasure_map volume
  let b : ℝ≥0 := addHaarScalarFactor M (volume : Measure X)
  have hb : 0 < b := addHaarScalarFactor_pos_of_isAddHaarMeasure M (volume : Measure X)
  have hM : M = b • (volume : Measure X) := isAddLeftInvariant_eq_smul M volume
  have hMap : (volume : Measure X).map e = ENNReal.ofReal (b : ℝ) • volume := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact hM
  have hE (x : X) (i : Fin (n + 1)) : e x i = s * x i := rfl
  have hY (x : X) : (fun i ↦ s⁻¹ * e x i) = x := by
    funext i
    rw [hE, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hEq (x : X) :
      openPathCompensatedGibbsDensity q r W H x =
        Real.exp (H 0) * scaledOpenPathCompensatedDensity q r W H (e x) := by
    unfold openPathCompensatedGibbsDensity scaledOpenPathCompensatedDensity
    change Real.exp _ = Real.exp _ * Real.exp (-W * openPathCompensatedEnergy q r (fun i ↦ s⁻¹ * e x i) +
      (H (fun i ↦ s⁻¹ * e x i) - H 0))
    rw [hY, ← Real.exp_add]
    congr 1
    ring
  exact map_normalizedPositiveDensityLaw_of_scaled_measure volume volume e e.continuous.measurable
    (Real.exp_pos _) (by exact_mod_cast hb) hMap
    (measurable_openPathCompensatedGibbsDensity q r W hH)
    (measurable_scaledOpenPathCompensatedDensity q r W hH) hI hS
    (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _) hEq

theorem tendsto_tvDist_openPathCompensatedGibbsProbabilityLaw_map_scale
    {n : ℕ} {q r L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k) (hWidth : Tendsto W atTop atTop)
    (hGap : ∀ k, L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt (W k))
    (H : ℕ → (Fin (n + 1) → ℝ) → ℝ) (hH : ∀ k, Measurable (H k))
    (hLip : ∀ k y, |H k y - H k 0| ≤ L * ∑ i, |y i|) :
    let hI (k : ℕ) := integrable_openPathCompensatedGibbsDensity hq hq' hr hr' (hW k) (hGap k) (hH k) (hLip k)
    Tendsto (fun k ↦ tvDist
      ((openPathCompensatedGibbsProbabilityLaw q r (W k) (H k) (hH k) (hI k)).map
        (fun x i ↦ Real.sqrt (W k) * x i) : Measure (Fin (n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  intro hI
  have hS (k : ℕ) := integrable_scaledOpenPathCompensatedDensity hq hq' hr hr' (hW k) (hGap k) (hH k) (hLip k)
  refine (tendsto_tvDist_scaledOpenPathCompensatedProbabilityLaw_gaussian hq hq' hr hr'
    W hW hWidth hGap H hH hLip).congr fun k ↦ ?_
  rw [openPathCompensatedGibbsProbabilityLaw_map_scale q r (W k) (zero_lt_one.trans_le (hW k)) (H k) (hH k) (hI k) (hS k)]

end NHBandPoisson
