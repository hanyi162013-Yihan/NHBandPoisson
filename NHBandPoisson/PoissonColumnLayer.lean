module

public import Mathlib.MeasureTheory.Integral.Layercake

/-! Integrating strict tail bounds for the comparison of column norms
in Section 6.2. Both the coefficient and the integrals may be infinite. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem poisson_column_layer {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} {g : I → Ω → ℝ} {c : ℝ≥0∞}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hg : ∀ i, Measurable (g i)) (hg₀ : ∀ i x, 0 ≤ g i x)
    (h : ∀ t : ℝ, 0 < t → c * μ {x | t < f x} ≤ ∑ i, μ {x | t < g i x}) :
    c * (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (g i x) ∂μ := by
  have hm (F : Ω → ℝ) : Measurable (fun t ↦ μ {x | t < F x}) :=
    Antitone.measurable fun _ _ hst ↦ measure_mono fun _ hx ↦ lt_of_le_of_lt hst hx
  simp_rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hf₀) hf.aemeasurable,
    fun i ↦ lintegral_eq_lintegral_meas_lt μ (ae_of_all _ (hg₀ i)) (hg i).aemeasurable]
  rw [← lintegral_const_mul c (hm f), ← lintegral_finsetSum _ (fun i _ ↦ hm (g i))]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono h)

/-- Integrate the tail comparison only above the cutoff `u`.
`ENNReal.ofReal` discards the negative part of each excess. The
functions need no sign condition, and the proof also works for a
negative cutoff. -/
theorem poisson_column_layer_shift {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} {g : I → Ω → ℝ} {c : ℝ≥0∞} {u : ℝ}
    (hf : Measurable f) (hg : ∀ i, Measurable (g i)) (_hu : 0 ≤ u)
    (h : ∀ t : ℝ, 0 < t → c * μ {x | t+u < f x} ≤ ∑ i, μ {x | t+u < g i x}) :
    c * (∫⁻ x, ENNReal.ofReal (f x - u) ∂μ) ≤ ∑ i, ∫⁻ x, ENNReal.ofReal (g i x - u) ∂μ := by
  have hs (F : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
      {x | t < max (F x - u) 0} = {x | t+u < F x} := by
    ext x
    simp only [mem_ofPred_eq, lt_max_iff, not_lt.mpr ht.le, or_false, lt_sub_iff_add_lt]
  have h' : ∀ t : ℝ, 0 < t →
      c * μ {x | t < max (f x - u) 0} ≤ ∑ i, μ {x | t < max (g i x - u) 0} := by
    intro t ht
    simpa only [hs _ ht] using h t ht
  have hle := poisson_column_layer μ (f:=fun x ↦ max (f x - u) 0)
    (g:=fun i x ↦ max (g i x - u) 0)
    ((hf.sub_const u).max measurable_const) (fun _ ↦ le_max_right _ _)
    (fun i ↦ ((hg i).sub_const u).max measurable_const) (fun _ _ ↦ le_max_right _ _) h'
  simpa using hle

end NHBandPoisson
