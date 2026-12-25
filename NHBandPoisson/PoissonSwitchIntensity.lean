module

public import NHBandPoisson.PoissonSwitchIntensityMeasure

/-! On a real segment, the Poisson switch counting measure has
constant intensity `4 / π` on the segment interior. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem lintegral_ncard_nearestTieTimes_realInterval (a b : ℝ) :
    (∫⁻ p, ((nearestTieTimes (radialSpectralPoint p) ∩ Ioo a b).ncard : ℝ≥0∞) ∂law) =
      ENNReal.ofReal ((4/Real.pi)*(b-a)) := by
  by_cases hab : a < b
  · rw [lintegral_congr_ae ((ae_segmentNearestSwitchInteger_eq_ncard_nearestTieTimes_realInterval hab).mono
      (fun _ h ↦ congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)) h.symm)),
      lintegral_congr_ae (ae_coe_segmentNearestSwitchInteger (a : ℂ) (b : ℂ)),
      lintegral_segmentNearestSwitchCount,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonpos (sub_nonpos.mpr hab.le),neg_sub]
  · have hNonpos := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4/Real.pi) (sub_nonpos.mpr (le_of_not_gt hab))
    simp [Ioo_eq_empty_of_le (le_of_not_gt hab),ENNReal.ofReal_of_nonpos hNonpos]

theorem expectedPoissonSegmentSwitchMeasure_Ioo {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    expectedPoissonSegmentSwitchMeasure r (Ioo a b) =
      ENNReal.ofReal ((4/Real.pi)*(min r b-max 0 a)) := by
  rw [expectedPoissonSegmentSwitchMeasure_apply hr measurableSet_Ioo]
  simp only [segmentNearestTieTimes,inter_assoc,Ioo_inter_Ioo]
  exact lintegral_ncard_nearestTieTimes_realInterval _ _

theorem expectedPoissonSegmentSwitchMeasure_singleton {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    expectedPoissonSegmentSwitchMeasure r {a} = 0 := by
  rw [expectedPoissonSegmentSwitchMeasure_apply hr (measurableSet_singleton a)]
  calc
    (∫⁻ p, ((segmentNearestTieTimes r p ∩ {a}).ncard : ℝ≥0∞) ∂law) =
      ∫⁻ _ : State, 0 ∂law := by
        apply lintegral_congr_ae
        filter_upwards [ae_disjoint_segmentNearestTieTimes_of_countable r (countable_singleton a)] with p hp
        simp [disjoint_iff_inter_eq_empty.mp hp]
    _ = 0 := lintegral_zero

theorem expectedPoissonSegmentSwitchMeasure_eq {r : ℝ} (hr : 0 ≤ r) :
    expectedPoissonSegmentSwitchMeasure r =
      ENNReal.ofReal (4/Real.pi) • volume.restrict (Ioo 0 r) := by
  let M : Measure ℝ := ENNReal.ofReal (4/Real.pi) • volume.restrict (Ioo 0 r)
  have hSingle (b : ℝ) : M {b} = 0 := by
    change ENNReal.ofReal (4/Real.pi) * volume.restrict (Ioo 0 r) {b} = 0
    rw [Measure.restrict_apply (measurableSet_singleton b),
      measure_mono_null inter_subset_left (measure_singleton b),mul_zero]
  show expectedPoissonSegmentSwitchMeasure r = M
  symm
  apply Measure.ext_of_Ioc' _ _
  · intro a b _
    change ENNReal.ofReal (4/Real.pi) * volume.restrict (Ioo 0 r) (Ioc a b) ≠ ∞
    rw [Measure.restrict_apply measurableSet_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono inter_subset_left).trans_lt (show volume (Ioc a b) < ∞ by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
  · intro a b hab
    rw [← Ioo_union_right hab,measure_union (by simp) (measurableSet_singleton b),
      measure_union (by simp) (measurableSet_singleton b),hSingle,expectedPoissonSegmentSwitchMeasure_singleton hr,add_zero,add_zero]
    change ENNReal.ofReal (4/Real.pi) * volume.restrict (Ioo 0 r) (Ioo a b) = _
    rw [expectedPoissonSegmentSwitchMeasure_Ioo hr,Measure.restrict_apply measurableSet_Ioo,
      inter_comm, Ioo_inter_Ioo,Real.volume_Ioo,ENNReal.ofReal_mul (by positivity)]

theorem lintegral_ncard_segmentNearestTieTimes_inter {r : ℝ} (hr : 0 ≤ r) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (∫⁻ p, ((segmentNearestTieTimes r p ∩ B).ncard : ℝ≥0∞) ∂law) =
      ENNReal.ofReal (4/Real.pi) * volume (B ∩ Ioo 0 r) := by
  rw [← expectedPoissonSegmentSwitchMeasure_apply hr hB,expectedPoissonSegmentSwitchMeasure_eq hr]
  change ENNReal.ofReal (4/Real.pi) * volume.restrict (Ioo 0 r) B = _
  rw [Measure.restrict_apply hB]

theorem ae_disjoint_segmentNearestTieTimes_of_volume_null {r : ℝ} (hr : 0 ≤ r)
    {B : Set ℝ} (hB : MeasurableSet B) (hNull : volume (B ∩ Ioo 0 r) = 0) :
    ∀ᵐ p ∂law, Disjoint (segmentNearestTieTimes r p) B := by
  have hZero : (∫⁻ p, ((segmentNearestTieTimes r p ∩ B).ncard : ℝ≥0∞) ∂law) = 0 := by
    rw [lintegral_ncard_segmentNearestTieTimes_inter hr hB,hNull,mul_zero]
  filter_upwards [(lintegral_eq_zero_iff' (aemeasurable_ncard_segmentNearestTieTimes_inter hr hB)).mp hZero,
    ae_segmentNearestTieTimes_finite hr] with p hp hf
  change ((segmentNearestTieTimes r p ∩ B).ncard : ℝ≥0∞) = 0 at hp
  exact disjoint_iff_inter_eq_empty.mpr ((ncard_eq_zero (hf.inter_of_left B)).mp (by exact_mod_cast hp))

end NHBandPoisson.PlanarPoissonSample
