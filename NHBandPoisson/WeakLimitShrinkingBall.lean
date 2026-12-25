module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A shrinking ball around a point of zero mass has vanishing
probability in any weakly convergent sequence. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measureReal_closedBall_of_weakLimit_singleton_eq_zero {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hP : Tendsto P atTop (𝓝 Q))
    (x : X) (hx : (Q : Measure X) {x} = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n : Measure X).real (Metric.closedBall x (r n))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun ε hε ↦ Eventually.of_forall fun _ ↦ hε.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  have hClose := tendsto_measure_cthickening_of_isClosed (μ := (Q : Measure X))
    (s := {x}) ⟨1, zero_lt_one, measure_ne_top _ _⟩ isClosed_singleton
  rw [hx] at hClose
  have hNear := hClose.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨δ, hδ, hSmall⟩ := Metric.mem_nhds_iff.mp hNear
  have hδ' : 0 < δ / 2 := half_pos hδ
  let F := Metric.cthickening (δ / 2) ({x} : Set X)
  have hF : (Q : Measure X) F < ENNReal.ofReal ε := by
    apply hSmall
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ']
    linarith
  have hUpper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP
    (F := F) Metric.isClosed_cthickening
  filter_upwards [eventually_lt_of_limsup_lt (hUpper.trans_lt hF),
    hr.eventually (Iio_mem_nhds hδ')] with n hn hRn
  have hSubset : Metric.closedBall x (r n) ⊆ F :=
    (Metric.closedBall_subset_closedBall hRn.le).trans (Metric.closedBall_subset_cthickening_singleton x _)
  refine (measureReal_mono hSubset).trans_lt ?_
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top (P n : Measure X) F)
    ENNReal.ofReal_ne_top).mpr hn).trans_eq (ENNReal.toReal_ofReal hε.le)

theorem tendsto_measureReal_closedBall_of_subseq_weakLimits_singleton_eq_zero {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → ProbabilityMeasure X) (x : X) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hP : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ Q : ProbabilityMeasure X,
        Tendsto (P ∘ ψ ∘ φ) atTop (𝓝 Q) ∧ (Q : Measure X) {x} = 0) :
    Tendsto (fun n ↦ (P n : Measure X).real (Metric.closedBall x (r n))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨η, _, hψη⟩ := strictMono_subseq_of_tendsto_atTop hψ
  obtain ⟨φ, hφ, Q, hQ, hx⟩ := hP (ψ ∘ η) hψη
  exact ⟨η ∘ φ, tendsto_measureReal_closedBall_of_weakLimit_singleton_eq_zero hQ
    x hx (hr.comp (hψη.comp hφ).tendsto_atTop)⟩

end NHBandPoisson
