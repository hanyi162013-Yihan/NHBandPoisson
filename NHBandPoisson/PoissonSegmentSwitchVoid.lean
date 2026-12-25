module

public import NHBandPoisson.PoissonSegmentSwitchInteger
public import NHBandPoisson.NearestAtomDistanceSharpAsymptotic

/-! The limiting segment count is zero precisely when the endpoints
share a nearest atom. The resulting void law has a Gaussian tail. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem dist_sq_difference_affine_on_segment (x y a b : ℂ) (t : ℝ) :
    dist x (a+(t : ℂ)*(b-a))^2 - dist y (a+(t : ℂ)*(b-a))^2 =
      (1-t)*(dist x a^2 - dist y a^2) + t*(dist x b^2 - dist y b^2) := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, zero_add]
  ring

theorem ae_nearestAtomAt_segment_of_eq_endpoints (a b : ℂ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∀ᵐ p ∂law, nearestAtomAt a p = nearestAtomAt b p →
      nearestAtomAt (a+(t : ℂ)*(b-a)) p = nearestAtomAt a p := by
  let c := a+(t : ℂ)*(b-a)
  have hAt (d : ℂ) : ∀ᵐ p ∂law,
      Injective (fun j ↦ dist (radialSpectralPoint p j) d) ∧
      Tendsto (fun j ↦ dist (radialSpectralPoint p j) d) atTop atTop :=
    (ae_distinct_radialSpectralPoint_distances d).and (ae_tendsto_radialSpectralPoint_dist_atTop d)
  filter_upwards [hAt a,hAt b,hAt c] with p ha hb hc hab
  change nearestAtomAt c p = nearestAtomAt a p
  by_contra hNe
  let u := nearestAtomAt a p
  let v := nearestAtomAt c p
  have hu : u ∈ range (radialSpectralPoint p) := by
    rw [show u = nearestAtomAt a p from rfl, nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  have hv : v ∈ range (radialSpectralPoint p) := by
    rw [show v = nearestAtomAt c p from rfl, nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  have huA : dist u a < dist v a := by
    rw [← hj]
    exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint a p ha.1 ha.2 _ (fun h ↦ hNe (hj.symm.trans h.symm))
  have huB : dist u b < dist v b := by
    rw [show u = nearestAtomAt b p from hab, ← hj]
    exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint b p hb.1 hb.2 _
      (fun h ↦ hNe (hj.symm.trans (h.symm.trans hab.symm)))
  have hvC : dist v c < dist u c := by
    rw [← hi]
    exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint c p hc.1 hc.2 _ (fun h ↦ hNe (h.trans hi))
  have hA := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr huA)
  have hB := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr huB)
  have hC := sub_pos.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hvC)
  have hConv : dist u c^2 - dist v c^2 ≤ 0 := by
    change dist u (a+(t : ℂ)*(b-a))^2 - dist v (a+(t : ℂ)*(b-a))^2 ≤ 0
    rw [dist_sq_difference_affine_on_segment]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hA.le)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hB.le)
  exact hConv.not_gt hC

theorem ae_segmentNearestSwitchInteger_eq_zero_iff (a b : ℂ) :
    ∀ᵐ p ∂law, segmentNearestSwitchInteger a b p = 0 ↔ nearestAtomAt a p = nearestAtomAt b p := by
  have hGrid : ∀ᵐ p ∂law, ∀ n j : ℕ, j ≤ 2^n →
      nearestAtomAt a p = nearestAtomAt b p → nearestAtomAt (dyadicSegmentCenter a b n j) p = nearestAtomAt a p := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hj : j ≤ 2^n
    · have ht : (j : ℝ)/(2:ℝ)^n ∈ Icc (0:ℝ) 1 := ⟨by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩
      exact (ae_nearestAtomAt_segment_of_eq_endpoints a b ht).mono fun _ hp _ ↦ hp
    · exact ae_of_all _ fun _ h ↦ (hj h).elim
  filter_upwards [ae_eventually_eq_segmentNearestSwitchInteger a b,hGrid] with p hp hGrid
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  constructor
  · intro h
    have hZ : dyadicNearestSwitchCount a b 0 p = 0 := by
      have hLe : dyadicNearestSwitchCount a b 0 p ≤ dyadicNearestSwitchCount a b N p :=
        monotone_dyadicNearestSwitchCount a b p (Nat.zero_le N)
      rw [hN N le_rfl,h] at hLe
      exact Nat.eq_zero_of_le_zero hLe
    have hOne : nearestSwitchIndicator a b p = 0 := by
      simpa [dyadicNearestSwitchCount, dyadicSegmentCenter, Finset.sum_range_succ] using hZ
    by_contra hn
    simp [nearestSwitchIndicator, hn] at hOne
  · intro h
    rw [← hN N le_rfl]
    unfold dyadicNearestSwitchCount
    apply Finset.sum_eq_zero
    intro j hj
    have h₁ : j+1 ≤ 2^N := Finset.mem_range.mp hj
    rw [nearestSwitchIndicator, hGrid N j (by omega) h, hGrid N (j+1) h₁ h]
    simp

theorem real_segmentNearestSwitchInteger_zero (a b : ℂ) :
    law.real {p | segmentNearestSwitchInteger a b p = 0} = nearestAtomDistanceProbability (dist a b) := by
  have hEq : law {p | segmentNearestSwitchInteger a b p = 0} =
      law {p | nearestAtomAt a p = nearestAtomAt b p} :=
    measure_congr ((ae_segmentNearestSwitchInteger_eq_zero_iff a b).mono fun _ hp ↦ eq_iff_iff.mpr hp)
  have hCompl : {p | nearestAtomAt a p = nearestAtomAt b p} = (distinctNearestPairEvent a b)ᶜ := by
    ext p
    simp [distinctNearestPairEvent]
  rw [measureReal_def,hEq, ← measureReal_def, hCompl,
    measureReal_compl (measurableSet_distinctNearestPairEvent a b), probReal_univ,
    real_distinctNearestPairEvent_eq]
  ring

theorem tendsto_exp_mul_segmentNearestSwitchInteger_zero :
    Tendsto (fun r : ℝ ↦ Real.exp (Real.pi*r^2/2) * law.real {p | segmentNearestSwitchInteger 0 (r : ℂ) p = 0})
      atTop (𝓝 (1/2)) := by
  apply tendsto_exp_pi_mul_sq_half_mul_nearestAtomDistanceProbability.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [real_segmentNearestSwitchInteger_zero, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr]

end NHBandPoisson.PlanarPoissonSample
