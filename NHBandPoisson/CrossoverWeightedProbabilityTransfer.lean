module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Square-integrable density weights preserve vanishing event
probabilities when the normalizing masses are bounded below. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem withDensity_apply_le_lintegral_sq_mul_measure_sqrt
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : Ω → ℝ≥0∞} (hd : Measurable d) {s : Set Ω} (hs : MeasurableSet s) :
    μ.withDensity d s ≤ (∫⁻ x, d x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) * (μ s) ^ (1 / 2 : ℝ) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hp hd.aemeasurable
    (g := fun _ : Ω ↦ 1) measurable_const.aemeasurable
  have hPow (x : Ω) : d x ^ (2 : ℝ) = d x ^ (2 : ℕ) := ENNReal.rpow_natCast _ 2
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ, hPow] at h
  rw [withDensity_apply _ hs]
  exact h.trans (mul_le_mul' ((ENNReal.rpow_le_rpow_iff (by norm_num)).mpr
    (lintegral_mono' Measure.restrict_le_self le_rfl)) le_rfl)

theorem tendsto_scaled_withDensity_apply_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (d : ∀ n, Ω n → ℝ≥0∞)
    (hd : ∀ n, Measurable (d n)) (s : ∀ n, Set (Ω n)) (hs : ∀ n, MeasurableSet (s n))
    (c : ℕ → ℝ≥0∞) {B M : ℝ≥0∞} (hB : B ≠ ⊤) (hM : M ≠ ⊤)
    (hD : ∀ᶠ n in atTop, (∫⁻ x, d n x ^ (2 : ℕ) ∂μ n) ≤ B)
    (hC : ∀ᶠ n in atTop, c n ≤ M)
    (hS : Tendsto (fun n ↦ μ n (s n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ c n * (μ n).withDensity (d n) (s n)) atTop (𝓝 0) := by
  let H := M * B ^ (1 / 2 : ℝ)
  have hH : H ≠ ⊤ := ENNReal.mul_ne_top hM (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB)
  have hRoot : Tendsto (fun n ↦ (μ n (s n)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)
    rw [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] at h
    change Tendsto ((fun a : ℝ≥0∞ ↦ a ^ (1 / 2 : ℝ)) ∘ (fun n ↦ μ n (s n))) atTop (𝓝 0)
    exact h.comp hS
  have hBound : Tendsto (fun n ↦ H * (μ n (s n)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ENNReal.Tendsto.const_mul (a := H) hRoot (Or.inr hH))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ ↦ bot_le)
  filter_upwards [hD, hC] with n hDn hCn
  calc
    _ ≤ M * ((∫⁻ x, d n x ^ (2 : ℕ) ∂μ n) ^ (1 / 2 : ℝ) * (μ n (s n)) ^ (1 / 2 : ℝ)) :=
      mul_le_mul' hCn (withDensity_apply_le_lintegral_sq_mul_measure_sqrt (μ n) (hd n) (hs n))
    _ ≤ _ := by
      unfold H
      rw [mul_assoc]
      exact mul_le_mul' le_rfl
        (mul_le_mul' ((ENNReal.rpow_le_rpow_iff (by norm_num)).mpr hDn) le_rfl)

end NHBandPoisson
