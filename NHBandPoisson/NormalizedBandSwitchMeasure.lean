module

public import NHBandPoisson.BulkGrowingSwitchProfile
public import NHBandPoisson.SwitchMeasureFiniteEnumeration

/-! The empirical measure of switch locations puts mass `1 / r` at
each switch rescaled to the unit interval. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

def normalizedBandSwitchObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (A : BandMatrix W L) :
    FiniteBorelObservation ℝ :=
  ⟨(Real.toNNReal (1/r)) • (segmentSwitchFiniteMeasure (bandSegmentUnfoldedPoints s z A) r).map (fun t ↦ t/r)⟩

theorem measurable_normalizedBandSwitchObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (normalizedBandSwitchObservation (W := W) (L := L) s z r) := by
  let M (A : BandMatrix W L) : Measure ℝ := segmentSwitchFiniteMeasure (bandSegmentUnfoldedPoints s z A) r
  have hM : Measurable M := measurable_subtype_coe.comp
    (measurable_segmentSwitchFiniteMeasure
      (fun i ↦ (measurable_pi_apply i).comp (measurable_unfoldedRingEigenvalues s z)) r)
  have hd : Measurable (fun t : ℝ ↦ t/r) := (continuous_id.div_const r).measurable
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  apply Measure.measurable_of_measurable_coe
  intro B hB
  change Measurable (fun A : BandMatrix W L ↦ ENNReal.ofReal (1/r) * (M A).map (fun t ↦ t/r) B)
  exact measurable_const.mul ((Measure.measurable_coe hB).comp ((Measure.measurable_map _ hd).comp hM))

theorem normalizedBandSwitchObservation_measure_compl_Ico_zero {W L : ℕ} (s : ℝ) (z : ℂ)
    {r : ℝ} (hr : 0 < r) (A : BandMatrix W L) :
    ((normalizedBandSwitchObservation s z r A).finiteMeasure : Measure ℝ) (Ico 0 1)ᶜ = 0 := by
  let x := bandSegmentUnfoldedPoints s z A
  let K := segmentPairTime x '' segmentProperTiePairs x r
  have hK : K.Finite := (Set.toFinite (segmentProperTiePairs x r)).image _
  have hd : Measurable (fun t : ℝ ↦ t/r) := (continuous_id.div_const r).measurable
  change ENNReal.ofReal (1/r)*((segmentSwitchFiniteMeasure x r : Measure ℝ).map (fun t ↦ t/r)) (Ico 0 1)ᶜ = 0
  rw [segmentSwitchFiniteMeasure_coe_of_finite_image _ _ hK,
    Measure.map_apply hd measurableSet_Ico.compl,
    Measure.restrict_apply (hd measurableSet_Ico.compl)]
  have he : (fun t : ℝ ↦ t/r) ⁻¹' (Ico 0 1)ᶜ ∩ K = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,hk⟩
    have hI : t ∈ Ioo 0 r := (image_segmentProperTiePairs_subset x r hk).2
    exact ht ⟨div_nonneg hI.1.le hr.le,(div_lt_one hr).mpr hI.2⟩
  rw [he,measure_empty,mul_zero]

theorem normalizedBandSwitchObservation_real_Iio {W L : ℕ} (s : ℝ) (z : ℂ)
    {r : ℝ} (hr : 0 < r) (A : BandMatrix W L) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hFinite : (bandSegmentTieTimes s z r A).Finite) :
    ((normalizedBandSwitchObservation s z r A).finiteMeasure : Measure ℝ).real (Iio t) =
      bandGeometricSwitchProfile s z r A t := by
  let x := bandSegmentUnfoldedPoints s z A
  let K := nearestTieTimes x ∩ Ioo 0 r
  have hK : K.Finite := hFinite
  have hRaw : (segmentPairTime x '' segmentProperTiePairs x r).Finite :=
    hK.subset (image_segmentProperTiePairs_subset x r)
  have hd : Measurable (fun v : ℝ ↦ v/r) := (continuous_id.div_const r).measurable
  have he : (fun v : ℝ ↦ v/r) ⁻¹' Iio t ∩ K = nearestTieTimes x ∩ Ioo 0 (t*r) := by
    have hTr : t*r ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hr.le
    ext v
    change (v/r < t ∧ v ∈ nearestTieTimes x ∧ 0 < v ∧ v < r) ↔
      (v ∈ nearestTieTimes x ∧ 0 < v ∧ v < t*r)
    rw [div_lt_iff₀ hr]
    exact ⟨fun h ↦ ⟨h.2.1,h.2.2.1,h.1⟩,fun h ↦ ⟨h.2.2,h.1,h.2.1,h.2.2.trans_le hTr⟩⟩
  have hSmall : (nearestTieTimes x ∩ Ioo 0 (t*r)).Finite :=
    hK.subset (he ▸ inter_subset_right)
  change (ENNReal.ofReal (1/r)*((segmentSwitchFiniteMeasure x r : Measure ℝ).map (fun v ↦ v/r)) (Iio t)).toReal =
    ((nearestTieTimes x ∩ Ioo 0 (t*r)).ncard:ℝ)/r
  rw [segmentSwitchFiniteMeasure_coe_of_finite_image _ _ hRaw,image_segmentProperTiePairs_eq_of_finite x r hK,
    Measure.map_apply hd measurableSet_Iio,Measure.restrict_apply (hd measurableSet_Iio),he,
    Measure.count_apply hSmall.measurableSet,← hSmall.cast_ncard_eq,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENat.toENNReal_coe,ENNReal.toReal_natCast,div_eq_mul_inv,mul_comm,mul_one]

def unitIntervalSwitchIntensity : FiniteMeasure ℝ :=
  ⟨ENNReal.ofReal (4/Real.pi) • volume.restrict (Ioo 0 1),⟨by
    change ENNReal.ofReal (4/Real.pi) * volume.restrict (Ioo 0 1) univ < ∞
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩⟩

theorem unitIntervalSwitchIntensity_measure_compl_Ico_zero :
    (unitIntervalSwitchIntensity : Measure ℝ) (Ico 0 1)ᶜ = 0 := by
  change ENNReal.ofReal (4/Real.pi) * volume.restrict (Ioo 0 1) (Ico 0 1)ᶜ = 0
  rw [Measure.restrict_apply measurableSet_Ico.compl,
    disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr Ioo_subset_Ico_self),
    measure_empty,mul_zero]

theorem unitIntervalSwitchIntensity_real_Iio {t : ℝ} (ht : t ∈ Icc 0 1) :
    (unitIntervalSwitchIntensity : Measure ℝ).real (Iio t) = (4/Real.pi)*t := by
  change (ENNReal.ofReal (4/Real.pi) * volume.restrict (Ioo 0 1) (Iio t)).toReal = _
  have he : Iio t ∩ Ioo 0 1 = Ioo 0 t := by
    ext v
    exact ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,h.1,h.2.trans_le ht.2⟩⟩
  rw [Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ioo,sub_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal ht.1]

end NHBandPoisson
