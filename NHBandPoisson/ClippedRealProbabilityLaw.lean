module

public import NHBandPoisson.RealWassersteinOne

/-! Clipping two laws to the same interval keeps their tail difference
there and makes it zero outside. Its integrated cost is always finite. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def clippedRealProbabilityLaw (R : ℝ) (P : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  P.map (fun x ↦ max (-R) (min R x))

private theorem measurable_real_clip (R : ℝ) : Measurable (fun x : ℝ ↦ max (-R) (min R x)) :=
  measurable_const.max (measurable_const.min measurable_id)

theorem measureReal_clippedRealProbabilityLaw_Ioi
    (P : ProbabilityMeasure ℝ) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    (clippedRealProbabilityLaw R P : Measure ℝ).real (Ioi t) =
      if t < -R then 1 else if t < R then (P : Measure ℝ).real (Ioi t) else 0 := by
  change ((P : Measure ℝ).map (fun x ↦ max (-R) (min R x))).real (Ioi t) = _
  rw [map_measureReal_apply (measurable_real_clip R) measurableSet_Ioi]
  by_cases hL : t < -R
  · rw [if_pos hL]
    have he : (fun x : ℝ ↦ max (-R) (min R x)) ⁻¹' Ioi t = univ := by
      ext x
      simp only [mem_preimage,mem_Ioi,mem_univ,iff_true]
      exact hL.trans_le (le_max_left _ _)
    rw [he,probReal_univ]
  · rw [if_neg hL]
    by_cases hU : t < R
    · rw [if_pos hU]
      congr 1
      ext x
      simp only [mem_preimage,mem_Ioi,lt_max_iff,lt_min_iff,hL,hU,false_or,true_and]
    · rw [if_neg hU]
      have he : (fun x : ℝ ↦ max (-R) (min R x)) ⁻¹' Ioi t = ∅ := by
        ext x
        simp only [mem_preimage,mem_Ioi,lt_max_iff,lt_min_iff,hL,hU,false_or,false_and,mem_empty_iff_false]
      rw [he,measureReal_empty]

theorem tail_sub_clippedRealProbabilityLaw
    (P Q : ProbabilityMeasure ℝ) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    (clippedRealProbabilityLaw R P : Measure ℝ).real (Ioi t) -
      (clippedRealProbabilityLaw R Q : Measure ℝ).real (Ioi t) =
    (Ico (-R) R).indicator (fun x ↦ (P : Measure ℝ).real (Ioi x)-(Q : Measure ℝ).real (Ioi x)) t := by
  rw [measureReal_clippedRealProbabilityLaw_Ioi P hR,measureReal_clippedRealProbabilityLaw_Ioi Q hR]
  by_cases hL : t < -R
  · have ht : t ∉ Ico (-R) R := fun ht ↦ hL.not_ge ht.1
    simp only [ite_eq_left hL,sub_self,indicator_of_notMem ht]
  · simp only [ite_eq_right hL]
    by_cases hU : t < R
    · simp only [ite_eq_left hU,indicator_of_mem (show t ∈ Ico (-R) R from ⟨le_of_not_gt hL,hU⟩)]
    · have ht : t ∉ Ico (-R) R := fun ht ↦ hU ht.2
      simp only [ite_eq_right hU,sub_self,indicator_of_notMem ht]

theorem measurable_measureReal_Ioi (μ : Measure ℝ) :
    Measurable (fun t : ℝ ↦ μ.real (Ioi t)) := by
  have h : Antitone (fun t : ℝ ↦ μ (Ioi t)) := fun _ _ hab ↦ measure_mono (Ioi_subset_Ioi hab)
  exact h.measurable.ennreal_toReal

theorem abs_measureReal_Ioi_sub_le_one (P Q : ProbabilityMeasure ℝ) (t : ℝ) :
    |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)| ≤ 1 := by
  have h₁ : (P : Measure ℝ).real (Ioi t) ≤ 1 := measureReal_le_one
  have h₂ : (Q : Measure ℝ).real (Ioi t) ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ (P : Measure ℝ).real (Ioi t) := measureReal_nonneg
  have h₄ : 0 ≤ (Q : Measure ℝ).real (Ioi t) := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem integrableOn_tail_sub_Ico (P Q : ProbabilityMeasure ℝ) (a b : ℝ) :
    IntegrableOn (fun t ↦ (P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)) (Ico a b) := by
  let ν := volume.restrict (Ico a b)
  haveI : IsFiniteMeasure ν :=
    ⟨by
      change (volume.restrict (Ico a b)) univ < ∞
      rw [Measure.restrict_apply_univ,Real.volume_Ico]
      exact ENNReal.ofReal_lt_top⟩
  refine (integrable_const (μ:=ν) (1:ℝ)).mono' ?_ ?_
  · exact ((measurable_measureReal_Ioi (P : Measure ℝ)).sub
      (measurable_measureReal_Ioi (Q : Measure ℝ))).aestronglyMeasurable
  · exact ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs]
      exact abs_measureReal_Ioi_sub_le_one P Q t

theorem integrable_tail_sub_clippedRealProbabilityLaw
    (P Q : ProbabilityMeasure ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun t ↦ (clippedRealProbabilityLaw R P : Measure ℝ).real (Ioi t) -
      (clippedRealProbabilityLaw R Q : Measure ℝ).real (Ioi t)) := by
  simp_rw [tail_sub_clippedRealProbabilityLaw P Q hR]
  exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_tail_sub_Ico P Q (-R) R)

theorem realWassersteinOne_clipped_eq_ofReal_integral_abs_tail_sub
    (P Q : ProbabilityMeasure ℝ) {R : ℝ} (hR : 0 ≤ R) :
    realWassersteinOne (clippedRealProbabilityLaw R P) (clippedRealProbabilityLaw R Q) =
      ENNReal.ofReal (∫ t in Ico (-R) R, |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)|) := by
  rw [realWassersteinOne_eq_ofReal_integral_abs_tail_sub _ _ (integrable_tail_sub_clippedRealProbabilityLaw P Q hR)]
  congr 1
  rw [← integral_indicator measurableSet_Ico]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change |(clippedRealProbabilityLaw R P : Measure ℝ).real (Ioi t) -
    (clippedRealProbabilityLaw R Q : Measure ℝ).real (Ioi t)| = _
  rw [tail_sub_clippedRealProbabilityLaw P Q hR]
  by_cases ht : t ∈ Ico (-R) R <;> simp [ht]

end NHBandPoisson
