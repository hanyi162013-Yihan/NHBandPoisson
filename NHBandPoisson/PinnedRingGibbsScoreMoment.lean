module

public import NHBandPoisson.PinnedRingGibbsQuadraticComparison

/-! The exponential moment bound for directional scores, normalized
as a statement about the Gibbs probability law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 5800000 in
theorem lintegral_exp_scoreAlong_pinnedRingGibbsProbabilityLaw_le {q δ W L : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (hW : 0 < W) (hgap : L < W/2)
    (k : ℕ) {H : RingIncrements (k+1) → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|)
    (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞)
    (v : RingIncrements (k+1)) (t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (t*scoreAlong q v y))
      ∂(pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))) ≤
      ENNReal.ofReal (Real.exp (L*(|t|/W)*(∑ i, |v.val i|)+
        7*(t^2/W)*(∑ i, v.val i^2))) := by
  let P : Measure (RingIncrements (k+1)) := pinnedRingGibbsProbabilityLaw k q W H hFin
  let μ := pinnedIncrementMeasure k
  let g := gibbsWeight q W H
  let f (y : RingIncrements (k+1)) := ENNReal.ofReal (Real.exp (t*scoreAlong q v y))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp ((measurable_scoreAlong q v).const_mul t).exp
  have hg : Measurable g := measurable_gibbsWeight q W hH
  have hP := toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt hq hδ hδ' hBulk hW hgap k hH hLip hFin
  obtain ⟨_,c,_,_,h⟩ := ringGibbsLogRatio_tilt_eq_density hq hδ hδ' hBulk hW hgap k hH hLip
  have hDensity : P = c • μ.withDensity g := hP.trans h
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hOne : c*(∫⁻ y,g y ∂μ) = 1 := by
    have h := congrArg (fun ν : Measure (RingIncrements (k+1)) ↦ ν univ) hDensity
    rw [measure_univ,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h.symm
  have hw := score_weighted_lintegral_le hq (by linarith : q ≤ 1) hW.le μ hH hLip v (t/W)
  have hScale : W*(t/W) = t := by field_simp
  have hScale' : 7*W*(t/W)^2 = 7*(t^2/W) := by
    field_simp
  rw [hScale,abs_div,abs_of_pos hW,hScale'] at hw
  let B := ENNReal.ofReal (Real.exp (L*(|t|/W)*(∑ i, |v.val i|)+
    7*(t^2/W)*(∑ i, v.val i^2)))
  have hF (y : RingIncrements (k+1)) : g y*f y =
      ENNReal.ofReal (Real.exp (-W*periodicEnergy q y.val+H y+t*scoreAlong q v y)) := by
    unfold g f gibbsWeight
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  change (∫⁻ y, f y ∂P) ≤ B
  rw [hDensity,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ hg hf,smul_eq_mul]
  calc
    _ ≤ c*(B*∫⁻ y,g y ∂μ) := by
      gcongr
      change (∫⁻ y,g y*f y ∂μ) ≤ B*∫⁻ y,g y ∂μ
      simp_rw [hF]
      exact hw
    _ = B := by rw [mul_left_comm,hOne,mul_one]

end NHBandPoisson
