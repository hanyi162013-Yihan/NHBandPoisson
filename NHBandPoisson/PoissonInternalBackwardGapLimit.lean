module

public import NHBandPoisson.FiniteObservationBackwardGaps
public import NHBandPoisson.PoissonBackwardGapEmpiricalLaw
public import NHBandPoisson.BulkGeometricSwitchPointProcess

/-! A segment readout omits at most its first predecessor gap.
Its empirical measure has the same growing-length limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 9000000 in
theorem internalBackwardGapMarks_bounds
    (M : LocallyFiniteBorelObservation ℝ) {K : Set ℝ} (hM : M.measure = Measure.count.restrict K)
    (r : ℝ) (O : FiniteBorelObservation ℝ) (hO : O.finiteMeasure.toMeasure = M.measure.restrict (Ioo 0 r))
    {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    (finiteObservationBackwardGapMarks O).finiteMeasure.toMeasure B ≤ lineBackwardGapMeasure M (Ioo 0 r ×ˢ B) ∧
      lineBackwardGapMeasure M (Ioo 0 r ×ˢ B) ≤ (finiteObservationBackwardGapMarks O).finiteMeasure.toMeasure B+1 := by
  let W := Ioo (0:ℝ) r
  let S := W ∩ K
  let N := restrictRealObservation M W
  have hN : locallyFiniteOrZeroRealMeasure O.finiteMeasure.toMeasure = N := by
    rw [hO,locallyFiniteOrZeroRealMeasure_restrict]
  have hNS : N.measure = Measure.count.restrict S := by
    change M.measure.restrict W = _
    rw [hM,Measure.restrict_restrict measurableSet_Ioo]
  have hPrev (t : ℝ) : finiteObservationBackwardGap O t < ∞ ↔ (Iio t ∩ S).Nonempty := by
    rw [finiteObservationBackwardGap,hN,backwardGapOfMeasure_count_lt_top_iff N hNS]
  have hEq (t : ℝ) (ht : t ∈ S) (hp : (Iio t ∩ S).Nonempty) :
      finiteObservationBackwardGap O t = backwardGapOfMeasure M t := by
    obtain ⟨u,hu⟩ := hp
    have hLt : backwardGapOfMeasure M t < ENNReal.ofReal (t-0) := by
      rw [backwardGapOfMeasure_lt_ofReal_iff,hM,Measure.restrict_apply measurableSet_Ioo,
        Measure.count_ne_zero_iff,sub_sub_cancel]
      exact ⟨u,⟨hu.2.1.1,hu.1⟩,hu.2.2⟩
    rw [finiteObservationBackwardGap,hN]
    exact backwardGapOfMeasure_restrict_Ioo_eq_of_lt M ht.1.2.le hLt
  let A := {t | finiteObservationBackwardGap O t ∈ B ∧ finiteObservationBackwardGap O t < ∞}
  let L := A ∩ S
  let G := (fun t ↦ (t,backwardGapOfMeasure M t)) ⁻¹' (W ×ˢ B) ∩ K
  let D := {t | t ∈ S ∧ ¬(Iio t ∩ S).Nonempty}
  have hL : (finiteObservationBackwardGapMarks O).finiteMeasure.toMeasure B = Measure.count L := by
    have hMeas : Measurable (finiteObservationBackwardGap O) := measurable_backwardGapOfMeasure_fixed _
    have hA : MeasurableSet A := (hMeas hB).inter (measurableSet_lt hMeas measurable_const)
    rw [finiteObservationBackwardGapMarks_apply O hB]
    change O.finiteMeasure.toMeasure A = _
    rw [hO,show M.measure.restrict W = N.measure from rfl,hNS,Measure.restrict_apply hA]
  have hG : lineBackwardGapMeasure M (Ioo 0 r ×ˢ B) = Measure.count G := by
    have hMB : MeasurableSet (Ioo (0:ℝ) r ×ˢ B) := measurableSet_Ioo.prod hB
    rw [lineBackwardGapMeasure,Measure.map_apply (measurable_backwardGapPair M) hMB,hM,
      Measure.restrict_apply (measurable_backwardGapPair M hMB)]
  have hLG : L ⊆ G := by
    intro t ht
    have hp := (hPrev t).mp ht.1.2
    have hMark : backwardGapOfMeasure M t ∈ B := hEq t ht.2 hp ▸ ht.1.1
    exact ⟨⟨ht.2.1,hMark⟩,ht.2.2⟩
  have hGL : G ⊆ L ∪ D := by
    intro t ht
    have hS : t ∈ S := ⟨ht.1.1,ht.2⟩
    by_cases h : (Iio t ∩ S).Nonempty
    · have hMark : backwardGapOfMeasure M t ∈ B := ht.1.2
      exact Or.inl ⟨⟨(hEq t hS h).symm ▸ hMark,(hPrev t).mpr h⟩,hS⟩
    · exact Or.inr ⟨hS,h⟩
  have hD : D.Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with h | he | h
    · exact (hy.2 ⟨x,h,hx.1⟩).elim
    · exact he
    · exact (hx.2 ⟨y,h,hy.1⟩).elim
  have hOne : Measure.count D ≤ 1 := by
    by_cases h : D.Nonempty
    · obtain ⟨t,ht⟩ := h
      exact (measure_mono (show D ⊆ {t} from fun x hx ↦ hD hx ht)).trans_eq (Measure.count_singleton t)
    · rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
      exact zero_le
  rw [hL,hG]
  exact ⟨measure_mono hLG,((measure_mono hGL).trans (measure_union_le _ _)).trans
    (add_le_add_right hOne _)⟩

namespace PlanarPoissonSample

theorem ae_poissonSegmentSwitchObservation_measure_eq_restrict_all :
    ∀ᵐ p ∂law, ∀ r : ℝ, (poissonSegmentSwitchObservation r p).finiteMeasure.toMeasure =
      (poissonLineSwitchObservation p).measure.restrict (Ioo 0 r) := by
  filter_upwards [ae_distinct_radialSpectralPoint_distances 0,ae_poissonLineSwitchObservation_measure_eq_count]
    with p hInj hM
  intro r
  let x := radialSpectralPoint p
  let K := nearestTieTimes x
  have hS : segmentProperTiePairs x r =
      lineProperTiePairs x ∩ segmentPairTime x ⁻¹' Ioo 0 r := by
    ext ij
    simp only [segmentProperTiePairs,lineProperTiePairs,mem_ofPred_eq,mem_inter_iff,mem_preimage]
    tauto
  have hImage : segmentPairTime x '' segmentProperTiePairs x r = K ∩ Ioo 0 r := by
    rw [hS,image_inter_preimage,image_lineProperTiePairs_eq _ hInj]
  have hFin : (K ∩ Ioo 0 r).Finite := by
    apply Measure.count_apply_lt_top.mp
    have h : (poissonLineSwitchObservation p).measure (Ioo 0 r) < ∞ :=
      (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top)
    rw [hM,Measure.restrict_apply measurableSet_Ioo,inter_comm] at h
    exact h
  change (segmentSwitchFiniteMeasure x r : Measure ℝ) = _
  rw [segmentSwitchFiniteMeasure_coe_of_finite_image _ _ (hImage.symm ▸ hFin),hImage,hM,
    Measure.restrict_restrict measurableSet_Ioo,inter_comm]

def poissonInternalBackwardGapEmpiricalMeasure (r : ℝ) (p : State) : FiniteMeasure ℝ≥0∞ :=
  (1/r:ℝ).toNNReal • (finiteObservationBackwardGapMarks (poissonSegmentSwitchObservation r p)).finiteMeasure

private theorem poissonInternalBackwardGapEmpiricalMeasure_real (r : ℝ) (hr : 0 < r) (p : State) (B : Set ℝ≥0∞) :
    (poissonInternalBackwardGapEmpiricalMeasure r p : Measure ℝ≥0∞).real B =
      ((finiteObservationBackwardGapMarks (poissonSegmentSwitchObservation r p)).finiteMeasure.toMeasure B).toReal/r := by
  rw [poissonInternalBackwardGapEmpiricalMeasure,FiniteMeasure.toMeasure_smul,measureReal_def,Measure.smul_apply]
  change (ENNReal.ofReal (1/r)*_).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),one_div,mul_comm,← div_eq_mul_inv]

theorem ae_tendsto_poissonInternalBackwardGapEmpiricalRate {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ (poissonInternalBackwardGapEmpiricalMeasure r p : Measure ℝ≥0∞).real B)
      atTop (𝓝 (poissonBackwardGapIntensity.real B)) := by
  filter_upwards [ae_tendsto_backwardGapMarkRate hB,ae_poissonLineSwitchObservation_measure_eq_count,
    ae_poissonSegmentSwitchObservation_measure_eq_restrict_all] with p hp hM hO
  let X (r : ℝ) := (poissonInternalBackwardGapEmpiricalMeasure r p : Measure ℝ≥0∞).real B
  let Y (r : ℝ) := (backwardGapMarkCount (Ioo 0 r) B p).toReal/r
  have hError : ∀ᶠ r : ℝ in atTop, Y r-1/r ≤ X r ∧ X r ≤ Y r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    let O := poissonSegmentSwitchObservation r p
    let A := (finiteObservationBackwardGapMarks O).finiteMeasure.toMeasure B
    let C := backwardGapMarkCount (Ioo 0 r) B p
    have h := internalBackwardGapMarks_bounds _ hM r O (hO r) hB
    have hA : A ≠ ∞ := measure_ne_top _ _
    have hC : C ≠ ∞ := (backwardGapMarkCount_Ioo_lt_top 0 r B p).ne
    have hUpper : A.toReal ≤ C.toReal := ENNReal.toReal_mono hC h.1
    have hLower : C.toReal ≤ A.toReal+1 := by
      have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA,ENNReal.one_ne_top⟩) h.2
      rw [ENNReal.toReal_add hA ENNReal.one_ne_top,ENNReal.toReal_one] at he
      exact he
    change Y r-1/r ≤ X r ∧ X r ≤ Y r
    rw [show X r = A.toReal/r from poissonInternalBackwardGapEmpiricalMeasure_real r hr p B]
    exact ⟨by rw [← sub_div]; exact div_le_div_of_nonneg_right (by change C.toReal-1 ≤ A.toReal; linarith) hr.le,
      div_le_div_of_nonneg_right hUpper hr.le⟩
  have hInv : Tendsto (fun r : ℝ ↦ 1/r) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0))
  have hLow := hp.sub hInv
  rw [sub_zero] at hLow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hp
    (hError.mono fun _ h ↦ h.1) (hError.mono fun _ h ↦ h.2)

theorem ae_tendsto_poissonInternalBackwardGapEmpiricalMeasure :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ poissonInternalBackwardGapEmpiricalMeasure r p) atTop
      (𝓝 poissonBackwardGapIntensityFinite) := by
  let B := countableBasisUnion ℝ≥0∞
  have hB U : MeasurableSet (B U) := (isOpen_countableBasisUnion U).measurableSet
  filter_upwards [ae_all_iff.mpr fun U ↦ ae_tendsto_poissonInternalBackwardGapEmpiricalRate (hB U),
    ae_tendsto_poissonInternalBackwardGapEmpiricalRate (B := univ) MeasurableSet.univ] with p hp hMass
  exact tendsto_finiteMeasure_of_basisUnions poissonBackwardGapIntensityFinite_ne_zero
    (NNReal.tendsto_coe.mp hMass) (fun U ↦ NNReal.tendsto_coe.mp (hp U))

end PlanarPoissonSample

end NHBandPoisson
