module

public import NHBandPoisson.PoissonSwitchBridgeKolmogorovLaw

/-! The upper and lower extrema of the Brownian bridge have a joint
distribution given by alternating reflection at two unequal levels. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set

namespace NHBandPoisson

def unitIntervalExtremePair (f : C(unitInterval, ℝ)) : ℝ × ℝ :=
  (unitIntervalSupremum f,unitIntervalSupremum (-f))

theorem continuous_unitIntervalExtremePair : Continuous unitIntervalExtremePair :=
  continuous_unitIntervalSupremum.prodMk (continuous_unitIntervalSupremum.comp continuous_neg)

theorem unitIntervalAlternatingHitSet_one_up_center (a c : ℝ) :
    unitIntervalAlternatingHitSet a c 1 true = unitIntervalAlternatingHitSet (c+a) 0 1 true := by
  ext f
  change unitIntervalAlternatingHitsFrom a c f 1 true 0 ↔
    unitIntervalAlternatingHitsFrom (c+a) 0 f 1 true 0
  constructor <;> rintro ⟨t,ht,h,_⟩ <;> refine ⟨t,ht,?_,trivial⟩ <;>
    simp [signedLevelOffset] at h ⊢ <;> linarith

theorem unitIntervalAlternatingHitSet_one_down_center (a c : ℝ) :
    unitIntervalAlternatingHitSet a c 1 false =
      (fun f : C(unitInterval, ℝ) ↦ -f) ⁻¹' unitIntervalAlternatingHitSet (a-c) 0 1 true := by
  ext f
  change unitIntervalAlternatingHitsFrom a c f 1 false 0 ↔
    unitIntervalAlternatingHitsFrom (a-c) 0 (-f) 1 true 0
  constructor <;> rintro ⟨t,ht,h,_⟩ <;> refine ⟨t,ht,?_,trivial⟩ <;>
    simp [signedLevelOffset] at h ⊢ <;> linarith

namespace PlanarPoissonSample

def poissonSwitchBrownianBridgeExtremePairLaw : ProbabilityMeasure (ℝ × ℝ) :=
  poissonSwitchBrownianBridgePathLaw.map unitIntervalExtremePair

def poissonSwitchBridgeAsymmetricExceedance (u v : ℝ) : ℝ :=
  let a := (u+v)/2
  let c := (u-v)/2
  ∑' n : ℕ, (-1:ℝ)^n*(poissonSwitchBridgeCenteredAlternationWeight a c n+
    poissonSwitchBridgeCenteredAlternationWeight a (-c) n)

set_option maxHeartbeats 6000000 in
theorem measureReal_poissonSwitchBrownianBridgeExtremePairLaw_rectangle_compl
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ)).real
      ((Iic u ×ˢ Iic v)ᶜ) = poissonSwitchBridgeAsymmetricExceedance u v := by
  let a := (u+v)/2
  let c := (u-v)/2
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let N (f : C(unitInterval, ℝ)) := -f
  let A := unitIntervalAlternatingHitSet a c 1 true
  let B := unitIntervalAlternatingHitSet a c 1 false
  have hC : |c| < a := by
    dsimp [a,c]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hN : MeasurePreserving N μ μ :=
    ⟨continuous_neg.measurable,congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianBridgePathLaw_map_neg⟩
  have hA : pathAbove u =ᵐ[μ] A := by
    dsimp only [A]
    rw [unitIntervalAlternatingHitSet_one_up_center,show c+a = u by dsimp [a,c]; ring]
    exact ae_pathAbove_eq_closed_first_hit_bridge hu
  have hB : N ⁻¹' pathAbove v =ᵐ[μ] B := by
    dsimp only [B]
    rw [unitIntervalAlternatingHitSet_one_down_center,show a-c = v by dsimp [a,c]; ring]
    exact hN.quasiMeasurePreserving.ae (ae_pathAbove_eq_closed_first_hit_bridge hv)
  have he : unitIntervalExtremePair ⁻¹' (Iic u ×ˢ Iic v)ᶜ = pathAbove u ∪ N ⁻¹' pathAbove v := by
    ext f
    change ¬ (unitIntervalSupremum f ≤ u ∧ unitIntervalSupremum (-f) ≤ v) ↔
      ((∃ t, u < f t) ∨ (∃ t, v < (-f) t))
    simp only [not_and_or,not_le,lt_unitIntervalSupremum_iff]
  have hSet : (pathAbove u ∪ N ⁻¹' pathAbove v) =ᵐ[μ] A ∪ B := by
    filter_upwards [hA,hB] with f hf hg
    change (f ∈ pathAbove u ∨ f ∈ N ⁻¹' pathAbove v) = (f ∈ A ∨ f ∈ B)
    exact propext (or_congr (iff_of_eq hf) (iff_of_eq hg))
  change (μ.map unitIntervalExtremePair).real (Iic u ×ˢ Iic v)ᶜ = _
  rw [measureReal_def,Measure.map_apply continuous_unitIntervalExtremePair.measurable
    ((measurableSet_Iic.prod measurableSet_Iic).compl),he,← measureReal_def,measureReal_congr hSet]
  exact measureReal_poissonSwitchBrownianBridgePathLaw_either_first_hit_center hC

theorem measureReal_poissonSwitchBrownianBridgeExtremePairLaw_rectangle
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ)).real (Iic u ×ˢ Iic v) =
      1-poissonSwitchBridgeAsymmetricExceedance u v := by
  rw [← measureReal_poissonSwitchBrownianBridgeExtremePairLaw_rectangle_compl hu hv,
    probReal_compl_eq_one_sub (measurableSet_Iic.prod measurableSet_Iic),sub_sub_cancel]

theorem poissonSwitchBrownianBridgeExtremePairLaw_map_fst :
    poissonSwitchBrownianBridgeExtremePairLaw.map Prod.fst =
      poissonSwitchBrownianBridgeUpperMaximumLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  change (μ.map unitIntervalExtremePair).map Prod.fst = μ.map unitIntervalSupremum
  rw [Measure.map_map measurable_fst continuous_unitIntervalExtremePair.measurable]
  rfl

theorem poissonSwitchBrownianBridgeExtremePairLaw_map_snd :
    poissonSwitchBrownianBridgeExtremePairLaw.map Prod.snd =
      poissonSwitchBrownianBridgeUpperMaximumLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let N (f : C(unitInterval, ℝ)) := -f
  have hN : Measurable N := continuous_neg.measurable
  have he : μ.map N = μ :=
    congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianBridgePathLaw_map_neg
  change (μ.map unitIntervalExtremePair).map Prod.snd = μ.map unitIntervalSupremum
  rw [Measure.map_map measurable_snd continuous_unitIntervalExtremePair.measurable]
  change μ.map (unitIntervalSupremum ∘ N) = μ.map unitIntervalSupremum
  rw [← Measure.map_map continuous_unitIntervalSupremum.measurable hN,he]

private theorem measure_poissonSwitchBrownianBridgeUpperMaximumLaw_Iic_nonpos
    {a : ℝ} (ha : a ≤ 0) : (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ) (Iic a) = 0 := by
  let G := (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ)
  have hTail : G (Ioi 0) = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [← measureReal_def,measureReal_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi (a:=0) le_rfl]
    simp
  have hNull : G (Ioi (0:ℝ))ᶜ = 0 := by
    rw [measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,hTail,tsub_self]
  exact measure_mono_null (fun x hx ↦ not_lt_of_ge ((mem_Iic.mp hx).trans ha)) hNull

theorem measure_poissonSwitchBrownianBridgeUpperMaximumLaw_singleton (a : ℝ) :
    (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ) {a} = 0 := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  by_cases ha : 0 < a
  · change μ.map unitIntervalSupremum {a} = 0
    rw [Measure.map_apply continuous_unitIntervalSupremum.measurable (measurableSet_singleton _)]
    have hAE : ∀ᵐ f ∂μ, f ∉ unitIntervalSupremum ⁻¹' {a} := by
      filter_upwards [ae_pathAbove_eq_closed_first_hit_bridge ha] with f hf hn
      have hEq : unitIntervalSupremum f = a := hn
      obtain ⟨t,ht⟩ := (isCompact_range f.continuous).sSup_mem (range_nonempty f)
      have hHit : f ∈ unitIntervalAlternatingHitSet a 0 1 true := by
        refine ⟨t,t.2.1,?_,trivial⟩
        change f t = unitIntervalSupremum f at ht
        simp [signedLevelOffset,ht,hEq]
      have hAbove : f ∈ pathAbove a := (iff_of_eq hf).mpr hHit
      obtain ⟨s,hs⟩ := hAbove
      exact hs.not_ge (hEq ▸ le_unitIntervalSupremum f s)
    simpa only [ae_iff,mem_ofPred_eq,not_not,ofPred_mem_eq] using hAE
  · exact measure_mono_null (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))
      (measure_poissonSwitchBrownianBridgeUpperMaximumLaw_Iic_nonpos (le_of_not_gt ha))

theorem measure_poissonSwitchBrownianBridgeExtremePairLaw_frontier_rectangle (u v : ℝ) :
    (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ)) (frontier (Iic u ×ˢ Iic v)) = 0 := by
  let μ := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  have hF : μ (Prod.fst ⁻¹' {u}) = 0 := by
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton _)]
    change (poissonSwitchBrownianBridgeExtremePairLaw.map Prod.fst : ProbabilityMeasure ℝ).toMeasure {u} = 0
    rw [poissonSwitchBrownianBridgeExtremePairLaw_map_fst,measure_poissonSwitchBrownianBridgeUpperMaximumLaw_singleton]
  have hS : μ (Prod.snd ⁻¹' {v}) = 0 := by
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton _)]
    change (poissonSwitchBrownianBridgeExtremePairLaw.map Prod.snd : ProbabilityMeasure ℝ).toMeasure {v} = 0
    rw [poissonSwitchBrownianBridgeExtremePairLaw_map_snd,measure_poissonSwitchBrownianBridgeUpperMaximumLaw_singleton]
  change μ (frontier (Iic u ×ˢ Iic v)) = 0
  rw [frontier_prod_eq]
  apply measure_mono_null _ (measure_union_null hF hS)
  rintro p (hp | hp)
  · exact Or.inr (frontier_Iic_subset v hp.2)
  · exact Or.inl (frontier_Iic_subset u hp.1)

def poissonSwitchBridgeExtremePairCDF (u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then 1-poissonSwitchBridgeAsymmetricExceedance u v else 0

theorem measureReal_poissonSwitchBrownianBridgeExtremePairLaw_CDF (u v : ℝ) :
    (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ)).real (Iic u ×ˢ Iic v) =
      poissonSwitchBridgeExtremePairCDF u v := by
  let μ := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  unfold poissonSwitchBridgeExtremePairCDF
  split_ifs with h
  · exact measureReal_poissonSwitchBrownianBridgeExtremePairLaw_rectangle h.1 h.2
  have hNull : μ (Iic u ×ˢ Iic v) = 0 := by
    by_cases hu : 0 < u
    · have hv : v ≤ 0 := le_of_not_gt fun hv ↦ h ⟨hu,hv⟩
      apply measure_mono_null (t:=Prod.snd ⁻¹' Iic v) (fun p hp ↦ hp.2)
      rw [← Measure.map_apply measurable_snd measurableSet_Iic]
      change (poissonSwitchBrownianBridgeExtremePairLaw.map Prod.snd : ProbabilityMeasure ℝ).toMeasure
        (Iic v) = 0
      rw [poissonSwitchBrownianBridgeExtremePairLaw_map_snd]
      exact measure_poissonSwitchBrownianBridgeUpperMaximumLaw_Iic_nonpos hv
    · apply measure_mono_null (t:=Prod.fst ⁻¹' Iic u) (fun p hp ↦ hp.1)
      rw [← Measure.map_apply measurable_fst measurableSet_Iic]
      change (poissonSwitchBrownianBridgeExtremePairLaw.map Prod.fst : ProbabilityMeasure ℝ).toMeasure
        (Iic u) = 0
      rw [poissonSwitchBrownianBridgeExtremePairLaw_map_fst]
      exact measure_poissonSwitchBrownianBridgeUpperMaximumLaw_Iic_nonpos (le_of_not_gt hu)
  rw [measureReal_def,hNull,ENNReal.toReal_zero]

end PlanarPoissonSample

end NHBandPoisson
