module

public import NHBandPoisson.PoissonBackwardGapMean
public import NHBandPoisson.PoissonFixedBisectorGapNull

/-! A positive deterministic gap cannot occur between two nearest
ties. Thus the stationary predecessor-gap law has no atoms. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_lineSwitchCount_Iio_ne_zero_all :
    ∀ᵐ p ∂law, ∀ t : ℝ, poissonLineSwitchCount (Iio t) p ≠ 0 := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ ae_poissonLineSwitchCount_Iio_ne_zero (-(n:ℝ))] with p hp
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (-t)
  have hSub : Iio (-(n:ℝ)) ⊆ Iio t := Iio_subset_Iio (by linarith)
  exact hp n (le_antisymm ((measure_mono hSub).trans_eq ht) zero_le)

theorem ae_backwardGapOfMeasure_has_predecessor :
    ∀ᵐ p ∂law, ∀ t : ℝ, ∃ u, IsGreatest (Iio t ∩ nearestTieTimes (radialSpectralPoint p)) u ∧
      backwardGapOfMeasure (poissonLineSwitchObservation p) t = ENNReal.ofReal (t-u) := by
  filter_upwards [ae_lineSwitchCount_Iio_ne_zero_all,ae_poissonLineSwitchObservation_measure_eq_count]
    with p hp hCount
  intro t
  let e := Homeomorph.subLeft t
  let M := poissonLineSwitchObservation p
  let K := nearestTieTimes (radialSpectralPoint p)
  have hPre : e ⁻¹' Ioi 0 = Iio t := by
    ext u
    change 0 < t-u ↔ u < t
    exact sub_pos
  have hNonzero : (M.measure.map e) (Ioi 0) ≠ 0 := by
    rw [Measure.map_apply e.continuous.measurable measurableSet_Ioi,hPre]
    exact hp t
  obtain ⟨d,hd,hWait⟩ := exists_positiveArrival_from_realHomeomorph e M K hCount hNonzero
  obtain ⟨u,hu,he⟩ := hd.1.2
  have he' : t-u = d := he
  have huT : u < t := sub_pos.mp (he'.symm ▸ hd.1.1)
  refine ⟨u,⟨⟨huT,hu⟩,?_⟩,?_⟩
  · intro v hv
    have hDv : e v ∈ Ioi 0 ∩ e '' K := ⟨sub_pos.mpr hv.1,mem_image_of_mem e hv.2⟩
    have h := hd.2 hDv
    change d ≤ t-v at h
    linarith
  · change positiveMeasureArrival (M.measure.map e) = _
    rwa [he']

theorem poissonBackwardGapIntensity_pos_singleton_zero {s : ℝ} (hs : 0 < s) :
    poissonBackwardGapIntensity {ENNReal.ofReal s} = 0 := by
  rw [poissonBackwardGapIntensity,unitIntervalMarkIntensity_apply _ (measurableSet_singleton _),
    expectedPoissonLineBackwardGapMeasure_apply (measurableSet_Ioo.prod (measurableSet_singleton _))]
  have hAE : ∀ᵐ p ∂law, lineBackwardGapMeasure (poissonLineSwitchObservation p)
      (Ioo 0 1 ×ˢ {ENNReal.ofReal s}) = 0 := by
    filter_upwards [ae_backwardGapOfMeasure_has_predecessor,ae_no_nearestTieTimes_fixed_gap hs,
      ae_poissonLineSwitchObservation_measure_eq_count] with p hP hPair hCount
    let M := poissonLineSwitchObservation p
    let K := nearestTieTimes (radialSpectralPoint p)
    let B := Ioo (0:ℝ) 1 ×ˢ ({ENNReal.ofReal s} : Set ℝ≥0∞)
    let F (t : ℝ) := (t,backwardGapOfMeasure M t)
    have hB : MeasurableSet B := measurableSet_Ioo.prod (measurableSet_singleton _)
    have hf : Measurable F := measurable_backwardGapPair M
    change M.measure.map F B = 0
    rw [Measure.map_apply hf hB,show M.measure = Measure.count.restrict K from hCount,
      Measure.restrict_apply (hf hB),Measure.count_eq_zero_iff]
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,hK⟩
    obtain ⟨u,hu,hGap⟩ := hP t
    have htGap : backwardGapOfMeasure M t = ENNReal.ofReal s := ht.2
    have hEq : t-u = s := by
      have h := congrArg ENNReal.toReal (hGap.symm.trans htGap)
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1.1.le),ENNReal.toReal_ofReal hs.le] at h
    have hTime : u+s = t := by linarith
    exact hPair u hu.1.2 (hTime.symm ▸ hK)
  rw [lintegral_congr_ae hAE,lintegral_zero]

theorem poissonBackwardGapIntensity_singleton_zero (s : ℝ≥0∞) :
    poissonBackwardGapIntensity {s} = 0 := by
  rcases eq_or_ne s ∞ with rfl | hTop
  · exact poissonBackwardGapIntensity_top_zero
  rcases eq_or_ne s 0 with rfl | hZero
  · exact poissonBackwardGapIntensity_zero_zero
  have hs : 0 < s.toReal := ENNReal.toReal_pos hZero hTop
  simpa only [ENNReal.ofReal_toReal hTop] using poissonBackwardGapIntensity_pos_singleton_zero hs

instance : NullSingletonClass poissonBackwardGapIntensity := ⟨poissonBackwardGapIntensity_singleton_zero⟩

instance : NullSingletonClass poissonBackwardGapLaw := by
  constructor
  intro s
  rw [poissonBackwardGapLaw,Measure.smul_apply,smul_eq_mul,poissonBackwardGapIntensity_singleton_zero,mul_zero]

end NHBandPoisson.PlanarPoissonSample
