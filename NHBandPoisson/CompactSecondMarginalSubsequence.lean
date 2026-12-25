module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A convergent first marginal and a common compact support for the
second marginal give joint weakly convergent subsequences. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_probabilityMeasure_prod_subsequence_of_compact_snd
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure (X × Y)) (Q : ProbabilityMeasure X)
    (hWeak : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 Q))
    (K : Set Y) (hK : IsCompact K)
    (hSupport : ∀ n, ∀ᵐ xy ∂(P n : Measure (X × Y)), xy.2 ∈ K) :
    ∃ (t : ℕ → ℕ) (Q' : ProbabilityMeasure (X × Y)), StrictMono t ∧ Q'.map Prod.fst = Q ∧
      Tendsto (P ∘ t) atTop (𝓝 Q') := by
  let R n := (P n).map Prod.fst
  have hRC : IsCompact (insert Q (range R)) := hWeak.isCompact_insert_range
  have hRT : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ range R} :=
    isTightMeasureSet_of_isCompact_closure
      (hRC.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hRC.isClosed))
  have hPT : IsTightMeasureSet {((μ : ProbabilityMeasure (X × Y)) : Measure (X × Y)) | μ ∈ range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨S, hS, hBound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hRT ε hε
    refine ⟨S ×ˢ K, hS.prod hK, ?_⟩
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    have hMP : MeasurePreserving Prod.fst (P n : Measure (X × Y)) (R n : Measure X) :=
      ⟨measurable_fst, rfl⟩
    calc
      _ ≤ (P n : Measure (X × Y)) (Prod.fst ⁻¹' Sᶜ) := by
        apply measure_mono_ae
        filter_upwards [hSupport n] with xy hxy hNot
        intro hx
        exact hNot ⟨hx, hxy⟩
      _ = (R n : Measure X) Sᶜ := hMP.measure_preimage hS.isClosed.measurableSet.compl.nullMeasurableSet
      _ ≤ ε := hBound _ ⟨R n, mem_range_self n, rfl⟩
  have hC : IsCompact (closure (range P)) := isCompact_closure_of_isTightMeasureSet hPT
  obtain ⟨Q', _, t, ht, hT⟩ := hC.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨t, Q', ht, ?_, hT⟩
  have hL := (ProbabilityMeasure.continuous_map (continuous_fst : Continuous (Prod.fst : X × Y → X))).continuousAt.tendsto.comp hT
  exact tendsto_nhds_unique hL (hWeak.comp ht.tendsto_atTop)

end NHBandPoisson
