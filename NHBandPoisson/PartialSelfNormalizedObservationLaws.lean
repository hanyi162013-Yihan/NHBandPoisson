module

public import NHBandPoisson.SelfNormalizedObservationLaws

/-! Observed-rate normalization of one coordinate preserves the
joint limit with an accompanying statistic. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem measurable_keep_coord_invSqrt_smul_observation {Ω I A X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {F : Ω → I → A × X} {G : Ω → I → ℝ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun p i ↦ ((F p i).1,(Real.sqrt (G p i))⁻¹ • (F p i).2)) := by
  apply Measurable.of_eval
  intro i
  have h := (measurable_pi_apply i).comp hF
  exact h.fst.prodMk (measurable_invSqrt_smul_observation h.snd ((measurable_pi_apply i).comp hG))

set_option maxHeartbeats 2000000 in
theorem tendsto_observationLaw_keep_coord_invSqrt_smul_of_ae_tendsto_rate {Ω I A X : Type*}
    [MeasurableSpace Ω] [Fintype I] [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ → Ω → I → A × X} {G : ℕ → Ω → I → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n)) {c : ℝ} (hc : 0 < c)
    (hRate : ∀ᵐ p ∂μ, Tendsto (fun n ↦ G n p) atTop (𝓝 (fun _ ↦ c)))
    {Q : ProbabilityMeasure (I → A × X)}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hF n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (measurable_keep_coord_invSqrt_smul_observation (hF n) (hG n)))
      atTop (𝓝 (Q.map (fun x i ↦ ((x i).1,(Real.sqrt c)⁻¹ • (x i).2)))) := by
  let J (x : I → A × X) := (x,fun _ : I ↦ c)
  let T (x : (I → A × X) × (I → ℝ)) (i : I) :=
    ((x.1 i).1,(Real.sqrt (max (c/2) (x.2 i)))⁻¹ • (x.1 i).2)
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hT : Continuous T := by
    apply continuous_pi
    intro i
    have hCoord := (continuous_apply i).comp (continuous_fst (X:=I → A × X) (Y:=I → ℝ))
    have h : Continuous (fun x : (I → A × X) × (I → ℝ) ↦ Real.sqrt (max (c/2) (x.2 i))) :=
      Real.continuous_sqrt.comp (continuous_const.max ((continuous_apply i).comp continuous_snd))
    exact hCoord.fst.prodMk ((h.inv₀ fun _ ↦
      (Real.sqrt_pos_of_pos ((half_pos hc).trans_le (le_max_left _ _))).ne').smul hCoord.snd)
  have hH n : Measurable (fun p ↦ T (F n p,G n p)) := hT.measurable.comp ((hF n).prodMk (hG n))
  have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
    (tendsto_observationLaw_prod_of_ae_tendsto_const μ hF hG hRate hLaw)
  have hEquiv : (Q.map J).map T = Q.map (fun x i ↦ ((x i).1,(Real.sqrt c)⁻¹ • (x i).2)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Q:Measure (I → A × X)).map J).map T = _
    rw [Measure.map_map hT.measurable hJ.measurable]
    congr 1
    funext x i
    change ((x i).1,(Real.sqrt (max (c/2) c))⁻¹ • (x i).2) = _
    rw [max_eq_right (half_le_self hc.le)]
  rw [hEquiv] at h
  have h' : Tendsto (fun n ↦ observationLaw μ (hH n)) atTop
      (𝓝 (Q.map (fun x i ↦ ((x i).1,(Real.sqrt c)⁻¹ • (x i).2)))) := by
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (fun p ↦ (F n p,G n p))).map T = μ.map (fun p ↦ T (F n p,G n p))
    rw [Measure.map_map hT.measurable ((hF n).prodMk (hG n))]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_eq μ hH
    (fun n ↦ measurable_keep_coord_invSqrt_smul_observation (hF n) (hG n)) ?_ h'
  filter_upwards [hRate] with p hp
  have hAll : ∀ᶠ n in atTop, ∀ i : I, c/2 < G n p i := eventually_all.mpr fun i ↦
    ((tendsto_pi_nhds.mp hp) i).eventually (lt_mem_nhds (half_lt_self hc))
  filter_upwards [hAll] with n hn
  funext i
  change ((F n p i).1,(Real.sqrt (max (c/2) (G n p i)))⁻¹ • (F n p i).2) =
    ((F n p i).1,(Real.sqrt (G n p i))⁻¹ • (F n p i).2)
  rw [max_eq_right (hn i).le]

end NHBandPoisson
