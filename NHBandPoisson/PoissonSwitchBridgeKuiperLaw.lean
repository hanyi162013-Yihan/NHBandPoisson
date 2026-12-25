module

public import NHBandPoisson.PoissonSwitchBridgeRangeDerivative
public import NHBandPoisson.PositivePartIntegralSlope

/-! The integrated joint extrema law gives the exact distribution of
the range of the continuous switch bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBrownianBridgeRangeLaw : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgeExtremePairLaw.map (fun p ↦ p.1+p.2)

private theorem ae_poissonSwitchBrownianBridgeExtremePairLaw_nonneg :
    ∀ᵐ p ∂(poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ)), 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  let Q := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  let B := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  have hB : ∀ᵐ f ∂B, f 1 = 0 := by
    change ∀ᵐ f ∂(Q.map unitIntervalBridge), f 1 = 0
    exact (ae_map_iff continuous_unitIntervalBridge.measurable.aemeasurable
      ((ContinuousMap.measurable_eval 1) (measurableSet_singleton (0:ℝ)))).mpr
        (ae_of_all _ unitIntervalBridge_one)
  change ∀ᵐ p ∂(B.map unitIntervalExtremePair), 0 ≤ p.1 ∧ 0 ≤ p.2
  apply (ae_map_iff continuous_unitIntervalExtremePair.measurable.aemeasurable
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd))).mpr
  filter_upwards [hB] with f hf
  have hUp := le_unitIntervalSupremum f 1
  have hDown := le_unitIntervalSupremum (-f) 1
  rw [hf] at hUp
  rw [ContinuousMap.neg_apply,hf,neg_zero] at hDown
  exact ⟨hUp,hDown⟩

private theorem positivePartIntegral_poissonSwitchBridgeRange_eq {x : ℝ} (hx : 0 < x) :
    positivePartIntegral (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
      (fun p ↦ p.1+p.2) x =
      x-2*(∫ u in Ioi (0:ℝ), switchBridgeGaussianKernel u)+
        2*x*(∑' n : ℕ, switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*x)) := by
  have h := intervalIntegral_real_cdf_nonnegative_pair _ ae_poissonSwitchBrownianBridgeExtremePairLaw_nonneg hx.le
  simp_rw [measureReal_poissonSwitchBrownianBridgeExtremePairLaw_CDF] at h
  unfold positivePartIntegral
  rw [← h,integral_poissonSwitchBridgeExtremePairCDF_along_sum hx]

theorem hasDerivAt_positivePartIntegral_poissonSwitchBridgeRange {x : ℝ} (hx : 0 < x) :
    HasDerivAt (positivePartIntegral (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
      (fun p ↦ p.1+p.2)) (1+2*(∑' n : ℕ, switchBridgeRangeDerivativeTerm n x)) x := by
  let C := 2*(∫ u in Ioi (0:ℝ), switchBridgeGaussianKernel u)
  have h := ((hasDerivAt_id x).sub_const C).add ((hasDerivAt_tsum_switchBridgeRangeTerm hx).const_mul 2)
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  change positivePartIntegral (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
      (fun p ↦ p.1+p.2) y =
    y-C+2*(∑' n : ℕ, y*switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*y))
  rw [positivePartIntegral_poissonSwitchBridgeRange_eq hy,tsum_mul_left]
  dsimp only [C]
  ring

theorem measureReal_poissonSwitchBrownianBridgeRangeLaw_cdfs {x : ℝ} (hx : 0 < x) :
    let d := 1+2*(∑' n : ℕ, switchBridgeRangeDerivativeTerm n x)
    (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ).real (Iic x) = d ∧
      (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ).real (Iio x) = d := by
  intro d
  let Q := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  let Y (p : ℝ × ℝ) := p.1+p.2
  have hY : Measurable Y := measurable_fst.add measurable_snd
  have hN : ∀ᵐ p ∂Q, 0 ≤ Y p :=
    ae_poissonSwitchBrownianBridgeExtremePairLaw_nonneg.mono fun p hp ↦ add_nonneg hp.1 hp.2
  have h := positivePartIntegral_hasDerivAt_eq_cdf Q hY hN (hasDerivAt_positivePartIntegral_poissonSwitchBridgeRange hx)
  change (Q.map Y).real (Iic x) = d ∧ (Q.map Y).real (Iio x) = d
  unfold Measure.real
  rw [Measure.map_apply hY measurableSet_Iic,Measure.map_apply hY measurableSet_Iio]
  exact ⟨h.1.symm,h.2.symm⟩

private theorem measure_poissonSwitchBrownianBridgeRangeLaw_Iic_nonpos
    {x : ℝ} (hx : x ≤ 0) :
    (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ) (Iic x) = 0 := by
  let Q := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  let Y (p : ℝ × ℝ) := p.1+p.2
  have hY : Measurable Y := measurable_fst.add measurable_snd
  have hZero : Q (Prod.fst ⁻¹' {(0:ℝ)}) = 0 := by
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton _)]
    change (poissonSwitchBrownianBridgeExtremePairLaw.map Prod.fst : ProbabilityMeasure ℝ).toMeasure {0} = 0
    rw [poissonSwitchBrownianBridgeExtremePairLaw_map_fst,measure_poissonSwitchBrownianBridgeUpperMaximumLaw_singleton]
  have hAE : ∀ᵐ p ∂Q, p.1 ≠ 0 := by
    rw [ae_iff]
    change Q {p : ℝ × ℝ | ¬ p.1 ≠ 0} = 0
    simp only [not_not]
    have he : {p : ℝ × ℝ | p.1 = 0} = Prod.fst ⁻¹' {(0:ℝ)} := rfl
    rwa [he]
  have hP : ∀ᵐ p ∂Q, 0 < Y p := by
    filter_upwards [hAE,ae_poissonSwitchBrownianBridgeExtremePairLaw_nonneg] with p hz hp
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hp.1 hz.symm) hp.2
  have hNull : Q (Y ⁻¹' Iic x) = 0 := by
    have hE : ∀ᵐ p ∂Q, p ∉ Y ⁻¹' Iic x := hP.mono fun _ hp hmem ↦ hp.not_ge ((mem_Iic.mp hmem).trans hx)
    simpa only [ae_iff,mem_ofPred_eq,not_not,ofPred_mem_eq] using hE
  change Q.map Y (Iic x) = 0
  rwa [Measure.map_apply hY measurableSet_Iic]

theorem measure_poissonSwitchBrownianBridgeRangeLaw_singleton (x : ℝ) :
    (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ) {x} = 0 := by
  let G := (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)
  by_cases hx : 0 < x
  · have hU : Iio x ∪ {x} = Iic x := by
      ext y
      exact le_iff_lt_or_eq.symm
    have hDis : Disjoint (Iio x) {x} := by
      apply disjoint_left.mpr
      intro y hy hy'
      exact (mem_Iio.mp hy).ne (mem_singleton_iff.mp hy')
    have h := measureReal_union (μ:=G) hDis (measurableSet_singleton x)
    rw [hU,(measureReal_poissonSwitchBrownianBridgeRangeLaw_cdfs hx).1,
      (measureReal_poissonSwitchBrownianBridgeRangeLaw_cdfs hx).2] at h
    exact (measureReal_eq_zero_iff (measure_ne_top G {x})).mp (by linarith)
  · exact measure_mono_null (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))
      (measure_poissonSwitchBrownianBridgeRangeLaw_Iic_nonpos (le_of_not_gt hx))

def poissonSwitchBridgeKuiperTail (x : ℝ) : ℝ :=
  if 0 < x then
    2*(∑' n : ℕ, (4*(((n+1:ℕ):ℝ)*x)^2/poissonSwitchVarianceRate-1)*
      switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*x))
  else 1

theorem measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi (x : ℝ) :
    (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ).real (Ioi x) = poissonSwitchBridgeKuiperTail x := by
  unfold poissonSwitchBridgeKuiperTail
  rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]
  split_ifs with hx
  · rw [(measureReal_poissonSwitchBrownianBridgeRangeLaw_cdfs hx).1]
    have h : (fun n : ℕ ↦ (4*(((n+1:ℕ):ℝ)*x)^2/poissonSwitchVarianceRate-1)*
      switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*x)) = fun n ↦ -switchBridgeRangeDerivativeTerm n x := by
      funext n
      unfold switchBridgeRangeDerivativeTerm
      ring
    rw [h,tsum_neg]
    ring
  · rw [measureReal_def,measure_poissonSwitchBrownianBridgeRangeLaw_Iic_nonpos (le_of_not_gt hx),
      ENNReal.toReal_zero,sub_zero]

end NHBandPoisson.PlanarPoissonSample
