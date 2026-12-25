module

public import NHBandPoisson.PoissonSwitchBridgeAlternatingSeries
public import NHBandPoisson.PoissonSwitchTwoSidedMaximumBounds

/-! The absolute maximum of the Brownian bridge has the Kolmogorov tail
at the variance scale of the Poisson switch process. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_pathAbove_eq_closed_first_hit_bridge {a : ℝ} (ha : 0 < a) :
    pathAbove a =ᵐ[(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))]
      unitIntervalAlternatingHitSet a 0 1 true := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let A := unitIntervalAlternatingHitSet a 0 1 true
  have hSub : pathAbove a ⊆ A := by
    rintro f ⟨t,ht⟩
    refine ⟨t,t.2.1,?_,trivial⟩
    simpa [signedLevelOffset] using ht.le
  apply ae_eq_of_subset_of_measure_ge hSub ?_ (measurableSet_pathAbove a).nullMeasurableSet
    (measure_ne_top μ A)
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top μ _)).mp
  change μ.real A ≤ μ.real (pathAbove a)
  rw [measureReal_poissonSwitchBrownianBridgePathLaw_crossing ha.le,
    measureReal_poissonSwitchBrownianBridgePathLaw_alternating_hits ha 1 true]
  simp

theorem ae_norm_tail_eq_closed_hits_bridge {a : ℝ} (ha : 0 < a) :
    {f : C(unitInterval, ℝ) | a < ‖f‖} =ᵐ[(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))]
      unitIntervalAlternatingHitSet a 0 1 true ∪ unitIntervalAlternatingHitSet a 0 1 false := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let N (f : C(unitInterval, ℝ)) := -f
  let E := pathAbove a
  let A := unitIntervalAlternatingHitSet a 0 1 true
  let B := unitIntervalAlternatingHitSet a 0 1 false
  have hN : MeasurePreserving N μ μ :=
    ⟨continuous_neg.measurable,congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianBridgePathLaw_map_neg⟩
  have hUp : E =ᵐ[μ] A := ae_pathAbove_eq_closed_first_hit_bridge ha
  have hDn := hN.quasiMeasurePreserving.tendsto_ae hUp
  change N ⁻¹' E =ᵐ[μ] N ⁻¹' A at hDn
  have hB : N ⁻¹' A = B := by
    ext f
    exact unitIntervalAlternatingHitsFrom_neg a f 1 true 0
  rw [hB] at hDn
  have hUnion : E ∪ N ⁻¹' E =ᵐ[μ] A ∪ B := by
    filter_upwards [hUp,hDn] with f hf hg
    change (f ∈ E ∨ f ∈ N ⁻¹' E) = (f ∈ A ∨ f ∈ B)
    exact propext (or_congr (iff_of_eq hf) (iff_of_eq hg))
  rwa [← pathAbove_union_neg_preimage_eq_norm_tail ha.le]

set_option maxHeartbeats 6000000 in
theorem measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi_eq_alternating_series
    {a : ℝ} (ha : 0 < a) :
    (poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ).real (Ioi a) =
      2*(∑' n : ℕ, (-1:ℝ)^n*poissonSwitchBridgeAlternationWeight a n) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  have he : (poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ).real (Ioi a) =
      μ.real {f | a < ‖f‖} :=
    congrArg ENNReal.toReal (Measure.map_apply continuous_norm.measurable measurableSet_Ioi)
  rw [he,measureReal_congr (ae_norm_tail_eq_closed_hits_bridge ha)]
  exact measureReal_poissonSwitchBrownianBridgePathLaw_either_first_hit ha

theorem measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi_zero :
    (poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ).real (Ioi 0) = 1 := by
  have h := (measureReal_poissonSwitchBrownianBridgeSupremumLaw_tail_bounds (a:=0) le_rfl).1
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,neg_zero,zero_div,Real.exp_zero] at h
  exact measureReal_le_one.antisymm h

def poissonSwitchBridgeKolmogorovTail (a : ℝ) : ℝ :=
  if 0 < a then 2*(∑' n : ℕ, (-1:ℝ)^n*poissonSwitchBridgeAlternationWeight a n) else 1

theorem measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi (a : ℝ) :
    (poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ).real (Ioi a) =
      poissonSwitchBridgeKolmogorovTail a := by
  unfold poissonSwitchBridgeKolmogorovTail
  split_ifs with ha
  · exact measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi_eq_alternating_series ha
  · have h := measureReal_mono (μ:=(poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ))
      (Ioi_subset_Ioi (le_of_not_gt ha))
    rw [measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi_zero] at h
    exact measureReal_le_one.antisymm h

theorem measure_poissonSwitchBrownianBridgeSupremumLaw_singleton (a : ℝ) :
    (poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ) {a} = 0 := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let G := (poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ)
  by_cases ha : 0 < a
  · change μ.map (fun f ↦ ‖f‖) {a} = 0
    rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton _)]
    have hn : ∀ᵐ f ∂μ, f ∉ (fun g : C(unitInterval, ℝ) ↦ ‖g‖) ⁻¹' {a} := by
      filter_upwards [ae_norm_tail_eq_closed_hits_bridge ha] with f hf h
      have hEq : ‖f‖ = a := h
      have hBoundary : f ∈ unitIntervalAlternatingHitSet a 0 1 true ∪
          unitIntervalAlternatingHitSet a 0 1 false := by
        have hNormPos : 0 < ‖f‖ := hEq ▸ ha
        have hNot : ¬ ∀ t : unitInterval, ‖f t‖ < ‖f‖ :=
          fun hh ↦ (lt_irrefl ‖f‖) ((f.norm_lt_iff hNormPos).mpr hh)
        obtain ⟨t,ht⟩ := not_forall.mp hNot
        have hAt : a ≤ |f t| := by rwa [hEq,Real.norm_eq_abs,not_lt] at ht
        rcases le_total 0 (f t) with htSign | htSign
        · left
          refine ⟨t,t.2.1,?_,trivial⟩
          simpa [signedLevelOffset,abs_of_nonneg htSign] using hAt
        · right
          refine ⟨t,t.2.1,?_,trivial⟩
          simpa [signedLevelOffset,abs_of_nonpos htSign] using hAt
      have hStrict : a < ‖f‖ := (iff_of_eq hf).mpr hBoundary
      exact hStrict.not_ge hEq.le
    simpa only [ae_iff,mem_ofPred_eq,not_not,ofPred_mem_eq] using hn
  · have hTail : G (Ioi 0) = 1 := (ENNReal.toReal_eq_one_iff _).mp
      measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi_zero
    have hNull : G (Iio (0:ℝ) ∪ {(0:ℝ)}) = 0 := by
      have hComp : Iio (0:ℝ) ∪ {(0:ℝ)} = (Ioi 0)ᶜ := by
        ext x
        simp only [mem_union,mem_Iio,mem_singleton_iff,mem_compl_iff,mem_Ioi,not_lt]
        exact le_iff_lt_or_eq.symm
      rw [hComp,measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,hTail,tsub_self]
    exact measure_mono_null (by
      intro x hx
      have hx' : x = a := hx
      exact hx'.symm ▸ (le_iff_lt_or_eq.mp (le_of_not_gt ha))) hNull

end NHBandPoisson.PlanarPoissonSample
