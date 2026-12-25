module

public import NHBandPoisson.FiniteBackwardGapLengthBound
public import NHBandPoisson.OpenUnitUniformScaling

/-! Within an internal cell, a Lebesgue-uniform observation site
has uniform fractional position. Summing the cells weights each gap by its length. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem map_volume_Ioo_offset_div {a b : ℝ} (hab : a < b) :
    ((volume : Measure ℝ).restrict (Ioo a b)).map (fun t ↦ (t-a)/(b-a)) =
      ENNReal.ofReal (b-a) • openUnitUniform := by
  let F (t : ℝ) := t-a
  have hF : MeasurePreserving F (volume : Measure ℝ) volume := by
    simpa only [F,sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)
  have hPre : F ⁻¹' Ioo 0 (b-a) = Ioo a b := by
    ext t
    change (0 < t-a ∧ t-a < b-a) ↔ a < t ∧ t < b
    exact and_congr sub_pos (sub_lt_sub_iff_right a)
  have hR : ((volume : Measure ℝ).restrict (Ioo a b)).map F =
      (volume : Measure ℝ).restrict (Ioo 0 (b-a)) := by
    have h := hF.restrict_preimage measurableSet_Ioo (s := Ioo 0 (b-a))
    rw [hPre] at h
    exact h.map_eq
  let D (t : ℝ) := t/(b-a)
  have hD : Measurable D := measurable_id.div_const (b-a)
  change ((volume : Measure ℝ).restrict (Ioo a b)).map (D ∘ F) = _
  rw [← Measure.map_map hD hF.measurable,hR]
  exact map_volume_openInterval_div (sub_pos.mpr hab)

private theorem withDensity_finsetSum_dirac {I X : Type*} [MeasurableSpace X]
    (S : Finset I) (T : I → X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∑ i ∈ S, Measure.dirac (T i)).withDensity g = ∑ i ∈ S, g (T i) • Measure.dirac (T i) := by
  ext A hA
  rw [withDensity_apply _ hA,← lintegral_indicator hA,
    lintegral_finsetSum_measure,Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_dirac' (T i) (hg.indicator hA),Measure.smul_apply,Measure.dirac_apply' _ hA,smul_eq_mul]
  by_cases hi : T i ∈ A <;> simp [hi]

private theorem finsetSum_prod_left {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (S : Finset I) (μ : I → Measure X) (ν : Measure Y) [SFinite ν] :
    (∑ i ∈ S, μ i).prod ν = ∑ i ∈ S, (μ i).prod ν := by
  ext A hA
  rw [Measure.prod_apply hA,Measure.finsetSum_apply,lintegral_finsetSum_measure]
  simp_rw [Measure.prod_apply hA]

def internalGapCellReadoutOfAtoms {I : Type*} (S : Finset I) (T : I → ℝ) : Measure (ℝ≥0∞ × ℝ) := by
  classical
  let G (i : I) := finiteObservationBackwardGap (FiniteBorelObservation.ofAtoms S T) (T i)
  exact ∑ i ∈ S.filter (fun i ↦ G i < ∞),
    ((volume : Measure ℝ).restrict (Ioo (T i-(G i).toReal) (T i))).map
      (fun t ↦ (G i,(t-(T i-(G i).toReal))/(G i).toReal))

set_option maxHeartbeats 8500000 in
theorem internalGapCellReadoutOfAtoms_eq_weightedGap_prod {I : Type*} [Fintype I] {T : I → ℝ}
    (hT : Injective T) :
    internalGapCellReadoutOfAtoms Finset.univ T =
      ((finiteObservationBackwardGapMarks (FiniteBorelObservation.ofAtoms Finset.univ T)).finiteMeasure.toMeasure
        |>.withDensity id).prod openUnitUniform := by
  classical
  let O := FiniteBorelObservation.ofAtoms Finset.univ T
  let G (i : I) := finiteObservationBackwardGap O (T i)
  let S := Finset.univ.filter (fun i ↦ G i < ∞)
  rw [finiteObservationBackwardGapMarks_ofAtoms]
  change (∑ i ∈ S, ((volume : Measure ℝ).restrict (Ioo (T i-(G i).toReal) (T i))).map
      (fun t ↦ (G i,(t-(T i-(G i).toReal))/(G i).toReal))) =
    ( (∑ i ∈ S, Measure.dirac (G i)).withDensity id).prod openUnitUniform
  rw [withDensity_finsetSum_dirac _ _ measurable_id,finsetSum_prod_left]
  apply Finset.sum_congr rfl
  intro i hi
  have hFin : G i < ∞ := (Finset.mem_filter.mp hi).2
  obtain ⟨j,hj⟩ := (finiteObservationOfAtoms_backwardGap_lt_top_iff hT i).mp hFin
  let A := Iio (T i) ∩ range T
  have hA : A.Finite := (finite_range T).subset inter_subset_right
  obtain ⟨u,hu⟩ := hA.isCompact.exists_isGreatest (show A.Nonempty from ⟨T j,hj,mem_range_self _⟩)
  obtain ⟨k,rfl⟩ := hu.1.2
  have hGap : G i = ENNReal.ofReal (T i-T k) :=
    finiteObservationOfAtoms_backwardGap_eq_of_greatest hT i k hu
  have hPos : 0 < (G i).toReal := by
    rw [hGap,ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1.1.le)]
    exact sub_pos.mpr hu.1.1
  let a := T i-(G i).toReal
  let D (t : ℝ) := (t-a)/(G i).toReal
  have hD : Measurable D := (measurable_id.sub_const a).div_const _
  have hAB : a < T i := sub_lt_self _ hPos
  have hDiff : T i-a = (G i).toReal := sub_sub_cancel _ _
  have hMap := map_volume_Ioo_offset_div hAB
  rw [hDiff,ENNReal.ofReal_toReal hFin.ne] at hMap
  change ((volume : Measure ℝ).restrict (Ioo a (T i))).map (Prod.mk (G i) ∘ D) =
    ((G i) • Measure.dirac (G i)).prod openUnitUniform
  rw [← Measure.map_map measurable_prodMk_left hD,hMap,Measure.map_smul _ measurable_prodMk_left.aemeasurable,
    Measure.prod_smul_left,Measure.dirac_prod]

end NHBandPoisson
