module

public import NHBandPoisson.SphericalMaximumGumbel
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Sequential convergence of varying readouts implies uniform
convergence on compact sets and transfers to weakly converging laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_probabilityMeasure_map_of_varying_readout {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {P : ℕ → ProbabilityMeasure X} {P₀ : ProbabilityMeasure X} (hP : Tendsto P atTop (𝓝 P₀))
    (F : ℕ → X → Y) (hF : ∀ n, Measurable (F n)) (G : X → Y) (hG : Continuous G)
    (hSeq : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ {x : ℕ → X} {x₀ : X},
      Tendsto x atTop (𝓝 x₀) → Tendsto (fun n ↦ F (ψ n) (x n)) atTop (𝓝 (G x₀))) :
    Tendsto (fun n ↦ (P n).map (F n)) atTop (𝓝 (P₀.map G)) := by
  let μ (n : ℕ) := (P n : Measure X)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (P n : Measure X))
  have hCompact : IsCompact (closure (range P)) := by
    apply hP.isCompact_insert_range.of_isClosed_subset isClosed_closure
    exact closure_minimal (subset_insert _ _) hP.isCompact_insert_range.isClosed
  have hT := isTightMeasureSet_of_isCompact_closure hCompact
  have hUniform {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ K, dist (G x) (F n x) < ε := by
    by_contra h
    have hBad : ∃ᶠ n in atTop, ∃ x ∈ K, ε ≤ dist (G x) (F n x) := by
      rw [not_eventually] at h
      exact h.mono (fun n hn ↦ by push Not at hn; exact hn)
    obtain ⟨ψ, hψ, hPts⟩ := exists_seq_forall_of_frequently hBad
    choose x hx hDist using hPts
    obtain ⟨x₀, _, φ, hφ, hX⟩ := hK.isSeqCompact (x := x) hx
    have hL := hSeq (ψ ∘ φ) (hψ.comp hφ.tendsto_atTop) hX
    have hR := (hG.tendsto x₀).comp hX
    have hD := hR.dist hL
    rw [dist_self] at hD
    obtain ⟨n, hn⟩ := (hD.eventually (Iio_mem_nhds hε)).exists
    exact (not_lt_of_ge (hDist (φ n))) hn
  have hLaw : Tendsto (fun n ↦ (P n).map G) atTop (𝓝 (P₀.map G)) :=
    ((ProbabilityMeasure.continuous_map hG).tendsto P₀).comp hP
  apply tendsto_observationLaw_of_dist_tendsto_zero μ (fun _ ↦ hG.measurable) hF hLaw
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · exact fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg
  · intro b hb
    obtain ⟨K, hK, hBound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT
      (ENNReal.ofReal (b / 2)) (ENNReal.ofReal_pos.mpr (half_pos hb))
    filter_upwards [hUniform hK hε] with n hn
    have hSub : {x | ε < dist (G x) (F n x)} ⊆ Kᶜ := by
      intro x hx
      exact fun hxK ↦ not_lt_of_ge (le_of_lt (hn x hxK)) hx
    have hMass : (μ n) Kᶜ ≤ ENNReal.ofReal (b / 2) :=
      hBound _ ⟨P n, mem_range_self n, rfl⟩
    exact (measureReal_mono hSub).trans_lt ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass).trans_lt
      (by rw [ENNReal.toReal_ofReal (half_pos hb).le]; linarith only [hb]))

end NHBandPoisson
