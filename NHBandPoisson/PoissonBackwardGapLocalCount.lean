module

public import NHBandPoisson.PoissonBackwardGapIntensity
public import NHBandPoisson.PoissonLineSwitchLocality

/-! Gaps below a fixed length in a unit interval can be read from
the switch measure in a deterministically extended interval. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def restrictRealObservation (M : LocallyFiniteBorelObservation ℝ) (B : Set ℝ) :
    LocallyFiniteBorelObservation ℝ := by
  letI := M.locallyFinite
  exact ⟨M.measure.restrict B,inferInstance⟩

theorem locallyFiniteOrZeroRealMeasure_restrict (M : LocallyFiniteBorelObservation ℝ) (B : Set ℝ) :
    locallyFiniteOrZeroRealMeasure (M.measure.restrict B) = restrictRealObservation M B := by
  letI := M.locallyFinite
  simp only [locallyFiniteOrZeroRealMeasure, dif_pos (inferInstance : IsLocallyFiniteMeasure (M.measure.restrict B))]
  rfl

theorem map_measure_sub_from_Ioo (M : Measure ℝ) (t r : ℝ) :
    (M.map (fun y : ℝ ↦ t-y)) (Ioo 0 r) = M (Ioo (t-r) t) := by
  rw [Measure.map_apply (f := fun y : ℝ ↦ t-y) (measurable_const.sub measurable_id) measurableSet_Ioo]
  congr 1
  ext y
  change (0 < t-y ∧ t-y < r) ↔ (t-r < y ∧ y < t)
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem backwardGapOfMeasure_lt_ofReal_iff (M : LocallyFiniteBorelObservation ℝ) (t r : ℝ) :
    backwardGapOfMeasure M t < ENNReal.ofReal r ↔ M.measure (Ioo (t-r) t) ≠ 0 := by
  rw [backwardGapOfMeasure,positiveMeasureArrival_lt_ofReal_iff,map_measure_sub_from_Ioo]

theorem restrictRealObservation_apply_backward_interval (M : LocallyFiniteBorelObservation ℝ)
    {l u t r : ℝ} (ht : t ≤ u) (hr : r ≤ t-l) :
    (restrictRealObservation M (Ioo l u)).measure (Ioo (t-r) t) = M.measure (Ioo (t-r) t) := by
  change M.measure.restrict (Ioo l u) (Ioo (t-r) t) = _
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr]
  exact Ioo_subset_Ioo (by linarith) ht

theorem backwardGapOfMeasure_restrict_Ioo_eq_of_lt
    (M : LocallyFiniteBorelObservation ℝ) {l u t : ℝ} (ht : t ≤ u)
    (hGap : backwardGapOfMeasure M t < ENNReal.ofReal (t-l)) :
    backwardGapOfMeasure (restrictRealObservation M (Ioo l u)) t = backwardGapOfMeasure M t := by
  let N := restrictRealObservation M (Ioo l u)
  have hN : backwardGapOfMeasure N t < ENNReal.ofReal (t-l) := by
    rw [backwardGapOfMeasure_lt_ofReal_iff] at hGap ⊢
    exact (restrictRealObservation_apply_backward_interval M ht le_rfl).symm ▸ hGap
  change backwardGapOfMeasure N t = _
  unfold backwardGapOfMeasure positiveMeasureArrival
  apply iInf_congr
  intro q
  simp only [map_measure_sub_from_Ioo]
  by_cases hq : (q:ℝ) ≤ t-l
  · rw [show N.measure (Ioo (t-(q:ℝ)) t) = M.measure (Ioo (t-(q:ℝ)) t) from
      restrictRealObservation_apply_backward_interval M ht hq]
  · have hLE := ENNReal.ofReal_le_ofReal (le_of_not_ge hq)
    have hM' := (backwardGapOfMeasure_lt_ofReal_iff M t q).mp (hGap.trans_le hLE)
    have hN' := (backwardGapOfMeasure_lt_ofReal_iff N t q).mp (hN.trans_le hLE)
    rw [ite_eq_right hM',ite_eq_right hN']

namespace PlanarPoissonSample

def backwardGapMarkCount (T : Set ℝ) (K : Set ℝ≥0∞) (p : State) : ℝ≥0∞ :=
  lineBackwardGapMeasure (poissonLineSwitchObservation p) (T ×ˢ K)

theorem measurable_backwardGapMarkCount {T : Set ℝ} {K : Set ℝ≥0∞} (hT : MeasurableSet T)
    (hK : MeasurableSet K) : Measurable (backwardGapMarkCount T K) :=
  (Measure.measurable_coe (hT.prod hK)).comp
    (measurable_lineBackwardGapMeasure.comp measurable_poissonLineSwitchObservation)

theorem lintegral_backwardGapMarkCount {T : Set ℝ} {K : Set ℝ≥0∞} (hT : MeasurableSet T)
    (hK : MeasurableSet K) :
    (∫⁻ p, backwardGapMarkCount T K p ∂law) = volume T * poissonBackwardGapIntensity K := by
  unfold backwardGapMarkCount
  rw [← expectedPoissonLineBackwardGapMeasure_apply (hT.prod hK),
    expectedPoissonLineBackwardGapMeasure_prod,Measure.prod_prod]

theorem backwardGapMarkCount_Ioo_lt_top (a b : ℝ) (K : Set ℝ≥0∞) (p : State) :
    backwardGapMarkCount (Ioo a b) K p < ∞ := by
  let M := poissonLineSwitchObservation p
  have hLe : backwardGapMarkCount (Ioo a b) K p ≤ M.measure (Ioo a b) := by
    calc
      _ ≤ lineBackwardGapMeasure M (Ioo a b ×ˢ univ) := measure_mono (Set.prod_mono Subset.rfl (subset_univ K))
      _ = _ := by
        rw [Set.prod_eq,preimage_univ,inter_univ,← Measure.map_apply measurable_fst measurableSet_Ioo,
          map_fst_lineBackwardGapMeasure]
  exact hLe.trans_lt ((measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top))

def localizedUnitBackwardGapCount (a R : ℝ) (K : Set ℝ≥0∞) (M : Measure ℝ) : ℝ≥0∞ :=
  lineBackwardGapMeasure (locallyFiniteOrZeroRealMeasure M) (Ioo a (a+1) ×ˢ (K ∩ Iio (ENNReal.ofReal R)))

theorem measurable_localizedUnitBackwardGapCount (a R : ℝ) {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    Measurable (localizedUnitBackwardGapCount a R K) :=
  (Measure.measurable_coe (measurableSet_Ioo.prod (hK.inter measurableSet_Iio))).comp
    (measurable_lineBackwardGapMeasure.comp measurable_locallyFiniteOrZeroRealMeasure)

theorem localizedUnitBackwardGapCount_eq (a : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {K : Set ℝ≥0∞} (hK : MeasurableSet K) (p : State) :
    localizedUnitBackwardGapCount a R K (poissonLocalLineSwitchMeasure (a-R) (R+1) p) =
      backwardGapMarkCount (Ioo a (a+1)) (K ∩ Iio (ENNReal.ofReal R)) p := by
  let M := poissonLineSwitchObservation p
  let J := Ioo (a-R) (a+1)
  let N := restrictRealObservation M J
  let T := Ioo a (a+1)
  let B := T ×ˢ (K ∩ Iio (ENNReal.ofReal R))
  let F (O : LocallyFiniteBorelObservation ℝ) (t : ℝ) := (t,backwardGapOfMeasure O t)
  have hB : MeasurableSet B := measurableSet_Ioo.prod (hK.inter measurableSet_Iio)
  have hF (O : LocallyFiniteBorelObservation ℝ) : Measurable (F O) := measurable_backwardGapPair O
  have hM : poissonLocalLineSwitchMeasure (a-R) (R+1) p = M.measure.restrict J := by
    unfold poissonLocalLineSwitchMeasure
    rw [show a-R+(R+1) = a+1 by ring]
  rw [localizedUnitBackwardGapCount,hM,locallyFiniteOrZeroRealMeasure_restrict]
  change N.measure.map (F N) B = M.measure.map (F M) B
  rw [Measure.map_apply (hF N) hB,Measure.map_apply (hF M) hB]
  change M.measure.restrict J (F N ⁻¹' B) = _
  rw [Measure.restrict_apply (hF N hB)]
  congr 1
  ext t
  by_cases ht : t ∈ T
  · have ht' : a < t ∧ t < a+1 := ht
    have hJ : t ∈ J := ⟨by linarith [ht'.1],ht'.2⟩
    have hRange : R < t-(a-R) := by linarith [ht'.1]
    have hThresh : backwardGapOfMeasure N t < ENNReal.ofReal R ↔
        backwardGapOfMeasure M t < ENNReal.ofReal R := by
      rw [backwardGapOfMeasure_lt_ofReal_iff,backwardGapOfMeasure_lt_ofReal_iff,
        show N.measure (Ioo (t-R) t) = _ from
          restrictRealObservation_apply_backward_interval M ht'.2.le hRange.le]
    change ((t ∈ T ∧ backwardGapOfMeasure N t ∈ K ∧
      backwardGapOfMeasure N t < ENNReal.ofReal R) ∧ t ∈ J) ↔
      t ∈ T ∧ backwardGapOfMeasure M t ∈ K ∧ backwardGapOfMeasure M t < ENNReal.ofReal R
    rw [hThresh]
    by_cases h : backwardGapOfMeasure M t < ENNReal.ofReal R
    · have he : backwardGapOfMeasure N t = backwardGapOfMeasure M t :=
        backwardGapOfMeasure_restrict_Ioo_eq_of_lt M ht'.2.le
          (h.trans_le (ENNReal.ofReal_le_ofReal hRange.le))
      simp only [he,ht,hJ,true_and,and_true]
    · simp only [h,and_false,false_and]
  · change (t ∈ T ∧ _) ∧ t ∈ J ↔ t ∈ T ∧ _
    simp only [ht,false_and]

end PlanarPoissonSample

end NHBandPoisson
