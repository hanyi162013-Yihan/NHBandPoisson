module

public import NHBandPoisson.FiniteBackwardGapConvergence
public import NHBandPoisson.BulkBackwardGapEmpiricalObservation

/-! The open intervals represented by internal predecessor gaps
are disjoint, so their total length is bounded by the segment length. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 9000000 in
theorem lintegral_finiteObservationBackwardGapMarks_le_length
    {I : Type*} [Fintype I] {r : ℝ} {T : I → ℝ}
    (hT : Injective T) (hIn : ∀ i, T i ∈ Ioo (0:ℝ) r) :
    (∫⁻ g, g ∂(finiteObservationBackwardGapMarks
      (FiniteBorelObservation.ofAtoms Finset.univ T)).finiteMeasure.toMeasure) ≤ ENNReal.ofReal r := by
  classical
  let M := FiniteBorelObservation.ofAtoms Finset.univ T
  let G (i : I) := finiteObservationBackwardGap M (T i)
  let S := Finset.univ.filter (fun i ↦ G i < ∞)
  let E (i : I) := Ioo (T i-(G i).toReal) (T i)
  have hPred (i : I) (hi : i ∈ S) : IsGreatest (Iio (T i) ∩ range T) (T i-(G i).toReal) := by
    have hg : G i < ∞ := (Finset.mem_filter.mp hi).2
    obtain ⟨j,hj⟩ := (finiteObservationOfAtoms_backwardGap_lt_top_iff hT i).mp hg
    let A := Iio (T i) ∩ range T
    have hA : A.Finite := (finite_range T).subset inter_subset_right
    obtain ⟨u,hu⟩ := hA.isCompact.exists_isGreatest (show A.Nonempty from ⟨T j,hj,mem_range_self _⟩)
    obtain ⟨k,rfl⟩ := hu.1.2
    have hG : G i = ENNReal.ofReal (T i-T k) :=
      finiteObservationOfAtoms_backwardGap_eq_of_greatest hT i k hu
    rw [hG,ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1.1.le),sub_sub_cancel]
    exact hu
  have hD (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) (hij : i ≠ j) :
      Disjoint (E i) (E j) := by
    apply disjoint_left.mpr
    intro t ht ht'
    have ht₀ : T i-(G i).toReal < t ∧ t < T i := ht
    have ht₁ : T j-(G j).toReal < t ∧ t < T j := ht'
    rcases lt_or_gt_of_ne (fun h ↦ hij (hT h)) with h | h
    · have hb := (hPred j hj).2 ⟨h,mem_range_self i⟩
      linarith [ht₀.2,ht₁.1]
    · have hb := (hPred i hi).2 ⟨h,mem_range_self j⟩
      linarith [ht₁.2,ht₀.1]
  have hU : (⋃ i ∈ S, E i) ⊆ Ioo (0:ℝ) r := by
    intro t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    obtain ⟨hi,ht⟩ := mem_iUnion.mp hi
    have hl : 0 < T i-(G i).toReal := by
      obtain ⟨k,hk⟩ := (hPred i hi).1.2
      rw [← hk]
      exact (hIn k).1
    exact ⟨hl.trans ht.1,ht.2.trans (hIn i).2⟩
  have hVol (i : I) (hi : i ∈ S) : (volume : Measure ℝ) (E i) = G i := by
    have hg : G i < ∞ := (Finset.mem_filter.mp hi).2
    rw [show E i = _ from rfl,Real.volume_Ioo,sub_sub_cancel,ENNReal.ofReal_toReal hg.ne]
  rw [finiteObservationBackwardGapMarks_ofAtoms]
  change (∫⁻ g, g ∂(∑ i ∈ S, Measure.dirac (G i))) ≤ _
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac]
  calc
    _ = ∑ i ∈ S, (volume : Measure ℝ) (E i) :=
      Finset.sum_congr rfl fun i hi ↦ (hVol i hi).symm
    _ = (volume : Measure ℝ) (⋃ i ∈ S, E i) :=
      (measure_biUnion_finset hD (fun _ _ ↦ measurableSet_Ioo)).symm
    _ ≤ (volume : Measure ℝ) (Ioo 0 r) := measure_mono hU
    _ = _ := by rw [Real.volume_Ioo,sub_zero]

theorem lintegral_finiteObservationBackwardGapMarks_bandSegment_le
    {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (A : BandMatrix W L) :
    (∫⁻ g, g ∂(finiteObservationBackwardGapMarks
      (bandSegmentSwitchObservation s z r A)).finiteMeasure.toMeasure) ≤ ENNReal.ofReal r := by
  let x := bandSegmentUnfoldedPoints s z A
  let K := segmentPairTime x '' segmentProperTiePairs x r
  have hK : K.Finite := (Set.toFinite (segmentProperTiePairs x r)).image _
  letI : Fintype K := hK.fintype
  let T (i : K) := i.val
  have hRange : K = range T := Subtype.range_coe.symm
  have hIn (i : K) : T i ∈ Ioo (0:ℝ) r :=
    (image_segmentProperTiePairs_subset x r i.property).2
  have hObs : bandSegmentSwitchObservation s z r A = FiniteBorelObservation.ofAtoms Finset.univ T :=
    segmentSwitchObservation_eq_ofAtoms x r Subtype.val_injective hRange
  rw [hObs]
  exact lintegral_finiteObservationBackwardGapMarks_le_length Subtype.val_injective hIn

theorem lintegral_bandJointInternalBackwardGapEmpiricalObservation_le_one
    {W L : ℕ} (s : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) (A : BandMatrix W L) (v : Bool) :
    (∫⁻ g, g ∂(bandJointInternalBackwardGapEmpiricalObservation s z r A v).finiteMeasure.toMeasure) ≤ 1 := by
  let Q := (finiteObservationBackwardGapMarks
    (bandSegmentSwitchObservation s z r (cutPairView A v))).finiteMeasure
  change (∫⁻ g, g ∂((1/r:ℝ).toNNReal • Q).toMeasure) ≤ _
  rw [FiniteMeasure.toMeasure_smul,lintegral_smul_measure]
  change ENNReal.ofReal (1/r)*(∫⁻ g,g ∂Q.toMeasure) ≤ _
  calc
    _ ≤ ENNReal.ofReal (1/r)*ENNReal.ofReal r := by
      gcongr
      exact lintegral_finiteObservationBackwardGapMarks_bandSegment_le s z r _
    _ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hr.ne',ENNReal.ofReal_one]

end NHBandPoisson
