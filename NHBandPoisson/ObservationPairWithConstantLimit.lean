module

public import NHBandPoisson.WeakObservationLawStability
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Under varying input measures, a coordinate converging in
probability to a constant can be adjoined to a weakly convergent law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace NHBandPoisson

theorem levyProkhorovDist_map_le_of_far_measure_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g) {d : ℝ} (hd : 0 ≤ d)
    (hFar : μ {x | d < dist (f x) (g x)} ≤ ENNReal.ofReal d) :
    levyProkhorovDist (μ.map f) (μ.map g) ≤ d := by
  have : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  apply levyProkhorovDist_le_of_forall_le _ _ hd
  intro ε B hε hB
  rw [Measure.map_apply hf hB, Measure.map_apply hg isOpen_thickening.measurableSet]
  have hIn : f ⁻¹' B ⊆ (g ⁻¹' thickening ε B) ∪ {x | d < dist (f x) (g x)} := by
    intro x hx
    by_cases h : d < dist (f x) (g x)
    · exact Or.inr h
    · refine Or.inl (mem_thickening_iff.mpr ⟨f x, hx, ?_⟩)
      exact (dist_comm _ _).trans_lt ((le_of_not_gt h).trans_lt hε)
  exact (measure_mono hIn).trans ((measure_union_le _ _).trans
    (add_le_add_right (hFar.trans (ENNReal.ofReal_le_ofReal hε.le)) _))

theorem tendsto_pairObservationLaw_of_constant_second {Ω : ℕ → Type*} {X Y : Type*}
    [∀ n, MeasurableSpace (Ω n)]
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace Y] [PseudoMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {f : ∀ n, Ω n → X} {g : ∀ n, Ω n → Y}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (ν : ProbabilityMeasure X) (c : Y)
    (hF : Tendsto (fun n ↦ observationLaw (μ n) (hf n)) atTop (𝓝 ν))
    (hG : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {x | ε < dist (g n x) c}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hf n).prodMk (hg n))) atTop
      (𝓝 (ν.map (fun x ↦ (x, c)))) := by
  let k (x : X) := (x, c)
  have hK : Continuous k := continuous_id.prodMk continuous_const
  let P n := observationLaw (μ n) ((hf n).prodMk (hg n))
  let Q n := observationLaw (μ n) ((hf n).prodMk (measurable_const (a := c)))
  have hQ n : Q n = (observationLaw (μ n) (hf n)).map k := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ n).map (k ∘ f n) = ((μ n).map (f n)).map k
    exact (Measure.map_map hK.measurable (hf n)).symm
  have hQlim : Tendsto Q atTop (𝓝 (ν.map k)) := by
    change Tendsto (fun n ↦ Q n) atTop (𝓝 (ν.map k))
    simp_rw [hQ]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hF hK
  let H := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X × Y)
  have hNear : Tendsto (fun n ↦ dist (H (Q n)) (H (P n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / 2
    have hd : 0 < d := half_pos hε
    filter_upwards [(tendsto_order.mp (hG d hd)).2 d hd] with n hn
    have hFar : (μ n) {x | d < dist ((f n x, c) : X × Y) (f n x, g n x)} ≤ ENNReal.ofReal d := by
      have he : {x | d < dist ((f n x, c) : X × Y) (f n x, g n x)} =
          {x | d < dist (g n x) c} := by
        ext x
        simp [Prod.dist_eq, dist_comm c]
      rw [he, ← ENNReal.ofReal_toReal (measure_ne_top (μ n) _)]
      exact ENNReal.ofReal_le_ofReal hn.le
    have hDist : dist (H (Q n)) (H (P n)) ≤ d :=
      levyProkhorovDist_map_le_of_far_measure_le (μ n) ((hf n).prodMk measurable_const)
        ((hf n).prodMk (hg n)) hd.le hFar
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hDist.trans_lt (half_lt_self hε)
  have hLim := ((H.continuous.tendsto (ν.map k)).comp hQlim).congr_dist hNear
  exact (H.symm.continuous.tendsto (H (ν.map k))).comp hLim

end NHBandPoisson
