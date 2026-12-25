module

public import NHBandPoisson.PoissonBackwardGapMean
public import NHBandPoisson.UniformLabelSelection

/-! The length of the cell containing a fixed observation site
has the size-biased law of the gap at a typical switch. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem lintegral_poissonBackwardGapIntensity_excess {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ g, ENNReal.ofReal (max (g.toReal-s) 0) ∂poissonBackwardGapIntensity) =
      ENNReal.ofReal (nearestAtomDistanceProbability s) := by
  have hMeas : Measurable (fun g : ℝ≥0∞ ↦ max (g.toReal-s) 0) :=
    (ENNReal.measurable_toReal.sub_const s).max measurable_const
  have hFin : ∀ᵐ g ∂poissonBackwardGapIntensity, g ≠ ∞ := by
    rw [ae_iff,show {g : ℝ≥0∞ | ¬g ≠ ∞} = {∞} by ext g; simp,
      poissonBackwardGapIntensity_top_zero]
  have hNonneg : 0 ≤ᵐ[poissonBackwardGapIntensity] (fun g : ℝ≥0∞ ↦ max (g.toReal-s) 0) :=
    ae_of_all _ fun _ ↦ le_max_right _ _
  rw [lintegral_eq_lintegral_meas_le _ hNonneg hMeas.aemeasurable,
    ← lintegral_poissonBackwardGapIntensity_shifted_survival hs]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi 0) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  apply measure_congr
  filter_upwards [hFin] with g hg
  apply propext
  change t ≤ max (g.toReal-s) 0 ↔ ENNReal.ofReal (s+t) ≤ g
  rw [le_max_iff,or_iff_left ht'.not_ge,le_sub_iff_add_le,add_comm t s]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).symm.trans
    (by rw [ENNReal.ofReal_toReal hg])

def poissonObservationCellLengthLaw : Measure ℝ≥0∞ :=
  poissonBackwardGapIntensity.withDensity id

instance : IsProbabilityMeasure poissonObservationCellLengthLaw :=
  ⟨by rw [poissonObservationCellLengthLaw,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]; exact lintegral_poissonBackwardGapIntensity_gap⟩

theorem ae_poissonBackwardGapIntensity_pos_lt_top :
    ∀ᵐ g ∂poissonBackwardGapIntensity, 0 < g ∧ g < ∞ := by
  have h0 : ∀ᵐ g ∂poissonBackwardGapIntensity, g ≠ 0 := by
    rw [ae_iff,show {g : ℝ≥0∞ | ¬g ≠ 0} = {0} by ext g; simp,
      poissonBackwardGapIntensity_zero_zero]
  have hT : ∀ᵐ g ∂poissonBackwardGapIntensity, g ≠ ∞ := by
    rw [ae_iff,show {g : ℝ≥0∞ | ¬g ≠ ∞} = {∞} by ext g; simp,
      poissonBackwardGapIntensity_top_zero]
  filter_upwards [h0,hT] with g hg hg'
  exact ⟨pos_iff_ne_zero.mpr hg,lt_top_iff_ne_top.mpr hg'⟩

theorem ae_poissonObservationCellLengthLaw_pos_lt_top :
    ∀ᵐ g ∂poissonObservationCellLengthLaw, 0 < g ∧ g < ∞ :=
  (withDensity_absolutelyContinuous poissonBackwardGapIntensity id).ae_le
    ae_poissonBackwardGapIntensity_pos_lt_top

def splitPoissonObservationCell (p : ℝ≥0∞ × ℝ) : ℝ≥0∞ × ℝ≥0∞ :=
  (ENNReal.ofReal (p.2*p.1.toReal),ENNReal.ofReal ((1-p.2)*p.1.toReal))

theorem measurable_splitPoissonObservationCell : Measurable splitPoissonObservationCell :=
  (measurable_snd.mul (ENNReal.measurable_toReal.comp measurable_fst)).ennreal_ofReal.prodMk
    (((measurable_const.sub measurable_snd).mul
      (ENNReal.measurable_toReal.comp measurable_fst)).ennreal_ofReal)

def splitPoissonObservationCellLaw : Measure (ℝ≥0∞ × ℝ≥0∞) :=
  (poissonObservationCellLengthLaw.prod openUnitUniform).map splitPoissonObservationCell

instance : IsProbabilityMeasure splitPoissonObservationCellLaw :=
  ⟨by rw [splitPoissonObservationCellLaw,Measure.map_apply measurable_splitPoissonObservationCell
    MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem openUnitUniform_Icc_inside {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    openUnitUniform (Icc a b) = ENNReal.ofReal (b-a) := by
  rw [openUnitUniform,Measure.restrict_apply measurableSet_Icc,← Real.volume_Icc]
  have hEq : Icc a b ∩ Icc (0:ℝ) 1 = Icc a b :=
    inter_eq_left.mpr (Icc_subset_Icc ha hb)
  calc
    volume (Icc a b ∩ Ioo 0 1) = volume (Icc a b ∩ Icc 0 1) :=
      measure_congr (EventuallyEqSet.inter EventuallyEq.rfl Ioo_ae_eq_Icc)
    _ = volume (Icc a b) := congrArg volume hEq

theorem measure_splitPoissonObservationCellLaw_survival {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    splitPoissonObservationCellLaw (Ici (ENNReal.ofReal s) ×ˢ Ici (ENNReal.ofReal t)) =
      ENNReal.ofReal (nearestAtomDistanceProbability (s+t)) := by
  let A := splitPoissonObservationCell ⁻¹' (Ici (ENNReal.ofReal s) ×ˢ Ici (ENNReal.ofReal t))
  have hA : MeasurableSet A :=
    (measurableSet_Ici.prod measurableSet_Ici).preimage measurable_splitPoissonObservationCell
  rw [splitPoissonObservationCellLaw,Measure.map_apply measurable_splitPoissonObservationCell
    (measurableSet_Ici.prod measurableSet_Ici)]
  change (poissonObservationCellLengthLaw.prod openUnitUniform) A = _
  rw [Measure.prod_apply hA,poissonObservationCellLengthLaw,
    lintegral_withDensity_eq_lintegral_mul _ measurable_id (measurable_measure_prodMk_left hA),
    ← lintegral_poissonBackwardGapIntensity_excess (add_nonneg hs ht)]
  apply lintegral_congr_ae
  filter_upwards [ae_poissonBackwardGapIntensity_pos_lt_top] with g hg
  have hG : 0 < g.toReal := ENNReal.toReal_pos hg.1.ne' hg.2.ne
  have hSlice : Prod.mk g ⁻¹' A =ᵐ[openUnitUniform] Icc (s/g.toReal) (1-t/g.toReal) := by
    filter_upwards [ae_mem_openUnitUniform] with u hu
    apply propext
    change (ENNReal.ofReal s ≤ ENNReal.ofReal (u*g.toReal) ∧
      ENNReal.ofReal t ≤ ENNReal.ofReal ((1-u)*g.toReal)) ↔
      s/g.toReal ≤ u ∧ u ≤ 1-t/g.toReal
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hu.1.le hG.le),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr hu.2.le) hG.le),
      ← div_le_iff₀ hG,← div_le_iff₀ hG]
    constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2]⟩
  change g * openUnitUniform (Prod.mk g ⁻¹' A) = _
  rw [measure_congr hSlice,openUnitUniform_Icc_inside (div_nonneg hs hG.le)
    (sub_le_self _ (div_nonneg ht hG.le))]
  calc
    g * ENNReal.ofReal (1-t/g.toReal-s/g.toReal) =
        ENNReal.ofReal g.toReal * ENNReal.ofReal (1-t/g.toReal-s/g.toReal) := by
      rw [ENNReal.ofReal_toReal hg.2.ne]
    _ = ENNReal.ofReal (g.toReal-(s+t)) := by
      rw [← ENNReal.ofReal_mul hG.le]
      congr 1
      field_simp
      ring
    _ = ENNReal.ofReal (max (g.toReal-(s+t)) 0) := by
      by_cases h : 0 ≤ g.toReal-(s+t)
      · rw [max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h),ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),ENNReal.ofReal_zero]

end NHBandPoisson.PlanarPoissonSample
