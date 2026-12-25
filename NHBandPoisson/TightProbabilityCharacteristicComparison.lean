module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! On a separable real Banach space, relative compactness and agreement
of limiting characteristic functions identify the weak limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_charFunDual_of_tendsto_probabilityMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 Q)) (L : E →L[ℝ] ℝ) :
    Tendsto (fun n ↦ charFunDual (P n : Measure E) L) atTop (𝓝 (charFunDual (Q : Measure E) L)) := by
  have hPush : Tendsto (fun n ↦ (P n).map L) atTop (𝓝 (Q.map L)) :=
    (ProbabilityMeasure.continuous_map L.continuous).tendsto Q |>.comp h
  have hChar := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hPush 1
  simpa only [ProbabilityMeasure.toMeasure_map, ← charFunDual_eq_charFun_map_one] using hChar

theorem tendsto_probabilityMeasure_of_isTight_of_charFunDual_sub_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E]
    {P Q : ℕ → ProbabilityMeasure E} {Q₀ : ProbabilityMeasure E}
    (hP : IsTightMeasureSet (range fun n ↦ (P n : Measure E))) (hQ : Tendsto Q atTop (𝓝 Q₀))
    (hChar : ∀ L : E →L[ℝ] ℝ, Tendsto (fun n ↦ ‖charFunDual (P n : Measure E) L -
      charFunDual (Q n : Measure E) L‖) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 Q₀) := by
  have hSet : {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ range P} =
      range (fun n ↦ (P n : Measure E)) := by
    ext U
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact mem_range_self n
    · rintro ⟨n, rfl⟩
      exact ⟨P n, mem_range_self n, rfl⟩
  have hC := isCompact_closure_of_isTightMeasureSet (S := range P) (hSet.symm ▸ hP)
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨R, _, φ, hφ, hR⟩ := hC.isSeqCompact (x := P ∘ ψ) (fun n ↦ subset_closure (mem_range_self (ψ n)))
  have hψφ := hψ.comp hφ.tendsto_atTop
  have hEq : R = Q₀ := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFunDual
    funext L
    have hp := tendsto_charFunDual_of_tendsto_probabilityMeasure hR L
    have hq := tendsto_charFunDual_of_tendsto_probabilityMeasure (hQ.comp hψφ) L
    have hZero := tendsto_nhds_unique (hp.sub hq).norm ((hChar L).comp hψφ)
    exact sub_eq_zero.mp (norm_eq_zero.mp hZero)
  exact ⟨φ, hEq ▸ hR⟩

end NHBandPoisson
