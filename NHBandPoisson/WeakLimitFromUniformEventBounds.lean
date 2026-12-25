module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Analysis.Real.Sqrt

/-! A small-event bound survives joint weak convergence of probability laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace NHBandPoisson

theorem measureReal_le_sqrt_of_tendsto {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X]
    {P Q : ℕ → ProbabilityMeasure X} {P₀ Q₀ : ProbabilityMeasure X}
    (hP : Tendsto P atTop (𝓝 P₀)) (hQ : Tendsto Q atTop (𝓝 Q₀))
    {C : ℝ} (hC : 0 ≤ C) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ U : Set X, MeasurableSet U →
      (P n : Measure X).real U ≤ d n + C * Real.sqrt ((Q n : Measure X).real U))
    {U : Set X} (hU : MeasurableSet U) :
    (P₀ : Measure X).real U ≤ C * Real.sqrt ((Q₀ : Measure X).real U) := by
  have hClosed (F : Set X) (hF : IsClosed F) :
      (P₀ : Measure X).real F ≤ C * Real.sqrt ((Q₀ : Measure X).real F) := by
    obtain ⟨r, hr, hNull⟩ := exists_null_frontiers_thickening ((P₀ : Measure X) + (Q₀ : Measure X)) F
    let V (j : ℕ) := Metric.thickening (r j) F
    have hAt (j : ℕ) : (P₀ : Measure X).real (V j) ≤ C * Real.sqrt ((Q₀ : Measure X).real (V j)) := by
      have hj := (hNull j).2
      change ((P₀ : Measure X) + (Q₀ : Measure X)) (frontier (V j)) = 0 at hj
      rw [Measure.add_apply, add_eq_zero] at hj
      have hPV := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP hj.1)
      have hQV := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ hj.2)
      have hRight := hd.add (((Real.continuous_sqrt.tendsto _).comp hQV).const_mul C)
      rw [zero_add] at hRight
      refine le_of_tendsto_of_tendsto hPV hRight (h.mono ?_)
      exact fun _ hn ↦ hn (V j) Metric.isOpen_thickening.measurableSet
    have hr' : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun j ↦ (hNull j).1⟩
    have hReal (μ : Measure X) [IsFiniteMeasure μ] :
        Tendsto (fun j ↦ μ.real (V j)) atTop (𝓝 (μ.real F)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ F)).comp
        ((tendsto_measure_thickening_of_isClosed ⟨1, zero_lt_one, measure_ne_top μ _⟩ hF).comp hr')
    exact le_of_tendsto_of_tendsto' (hReal (P₀ : Measure X))
      (((Real.continuous_sqrt.tendsto _).comp (hReal (Q₀ : Measure X))).const_mul C) hAt
  let b := C * Real.sqrt ((Q₀ : Measure X).real U)
  have hb : 0 ≤ b := mul_nonneg hC (Real.sqrt_nonneg _)
  by_contra! hlt
  have hMass : ENNReal.ofReal b < (P₀ : Measure X) U := by
    exact (ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt hlt)).mpr hlt |>.trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _))
  obtain ⟨F, hFU, ⟨_, hF⟩, hB⟩ :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite (P₀ : Measure X) hU _ hMass
  have hRealF : b < (P₀ : Measure X).real F :=
    (ENNReal.toReal_ofReal hb) ▸ ENNReal.toReal_strict_mono (measure_ne_top _ _) hB
  exact hRealF.not_ge ((hClosed F hF).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (measureReal_mono hFU)) hC))

theorem absolutelyContinuous_of_measureReal_le_sqrt {X : Type*} [MeasurableSpace X]
    {P Q : ProbabilityMeasure X} {C : ℝ}
    (h : ∀ U : Set X, MeasurableSet U → (P : Measure X).real U ≤ C * Real.sqrt ((Q : Measure X).real U)) :
    (P : Measure X) ≪ (Q : Measure X) := by
  intro U hU
  let V := toMeasurable (Q : Measure X) U
  have hV : (Q : Measure X) V = 0 := (measure_toMeasurable U).trans hU
  have hM := h V (measurableSet_toMeasurable _ _)
  simp only [measureReal_def, hV, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero] at hM
  have hP := le_antisymm hM ENNReal.toReal_nonneg
  exact measure_mono_null (subset_toMeasurable _ _) ((ENNReal.toReal_eq_zero_iff _).mp hP |>.resolve_right (measure_ne_top _ _))

end NHBandPoisson
