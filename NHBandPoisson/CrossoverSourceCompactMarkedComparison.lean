module

public import NHBandPoisson.CrossoverSourceWeightedExponential

/-! Weighted mean control passes to bounded complex tests and unit phases. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_crossoverSourceCompact_marked_of_weightedMean
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (w : ∀ n, Ω n → ℝ) (hw : ∀ n, Measurable (w n)) (hw₀ : ∀ n x, 0≤w n x)
    (a b v : ∀ n, Ω n → ℂ) (ha : ∀ n, Measurable (a n))
    (hb : ∀ n, Measurable (b n)) (hv : ∀ n, Measurable (v n))
    {B C : ℝ} (hB : ∀ n x, ‖b n x‖≤B) (hC : ∀ n x, ‖v n x‖≤C)
    (hI : ∀ᶠ n in atTop, Integrable (w n) (μ n) ∧
      Integrable (fun x ↦ w n x * ‖a n x‖) (μ n))
    (hErr : Tendsto (fun n ↦ ∫ x, w n x * ‖a n x - b n x‖ ∂μ n) atTop (𝓝 0))
    {T : ℂ} (hLim : Tendsto (fun n ↦ ∫ x, (w n x:ℂ) * v n x * b n x ∂μ n) atTop (𝓝 T)) :
    Tendsto (fun n ↦ ∫ x, (w n x:ℂ) * v n x * a n x ∂μ n) atTop (𝓝 T) := by
  let A n (x : Ω n) := (w n x:ℂ) * v n x * a n x
  let D n (x : Ω n) := (w n x:ℂ) * v n x * b n x
  have hmA (n : ℕ) : Measurable (A n) :=
    ((Complex.continuous_ofReal.measurable.comp (hw n)).mul (hv n)).mul (ha n)
  have hmD (n : ℕ) : Measurable (D n) :=
    ((Complex.continuous_ofReal.measurable.comp (hw n)).mul (hv n)).mul (hb n)
  have hDiff : Tendsto (fun n ↦ (∫ x, A n x ∂μ n) - ∫ x, D n x ∂μ n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hBound := hErr.const_mul C
    rw [mul_zero] at hBound
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hBound
    filter_upwards [hI] with n hn
    have hA : Integrable (A n) (μ n) :=
      (hn.2.const_mul C).mono' (hmA n).aestronglyMeasurable (.of_forall fun x ↦ by
        simp only [A,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw₀ n x)]
        calc
          w n x * ‖v n x‖ * ‖a n x‖ ≤ w n x * C * ‖a n x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC n x) (hw₀ n x)) (norm_nonneg _)
          _ = C * (w n x * ‖a n x‖) := by ring)
    have hD : Integrable (D n) (μ n) :=
      (hn.1.mul_const (C*B)).mono' (hmD n).aestronglyMeasurable (.of_forall fun x ↦ by
        simp only [D,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw₀ n x)]
        calc
          w n x * ‖v n x‖ * ‖b n x‖ = w n x * (‖v n x‖ * ‖b n x‖) := by ring
          _ ≤ w n x * (C*B) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hC n x) (hB n x) (norm_nonneg _) ((norm_nonneg _).trans (hC n x))) (hw₀ n x))
    have hErrI : Integrable (fun x ↦ w n x * ‖a n x - b n x‖) (μ n) :=
      (hn.2.add (hn.1.mul_const B)).mono'
        ((hw n).mul ((ha n).sub (hb n)).norm).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hw₀ n x) (norm_nonneg _))]
          calc
            _ ≤ w n x * (‖a n x‖ + ‖b n x‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw₀ n x)
            _ ≤ w n x * (‖a n x‖ + B) :=
              mul_le_mul_of_nonneg_left (add_le_add_right (hB n x) _) (hw₀ n x)
            _ = _ := mul_add ..)
    rw [← integral_sub hA hD, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hErrI.const_mul C) (.of_forall fun x ↦ ?_)
    simp only [A,D, ← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw₀ n x)]
    calc
      _ ≤ w n x * C * ‖a n x - b n x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC n x) (hw₀ n x)) (norm_nonneg _)
      _ = _ := by ring
  have h := hDiff.add hLim
  rw [zero_add] at h
  exact h.congr (fun n ↦ sub_add_cancel _ _)

end NHBandPoisson
