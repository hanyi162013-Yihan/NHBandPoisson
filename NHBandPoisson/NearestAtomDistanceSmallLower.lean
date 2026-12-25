module

public import NHBandPoisson.NearestAtomDistanceSmallUpper
public import NHBandPoisson.SharedNearestClosedConvexHull

/-! A fixed region opposite the second center supplies a linear lower
bound on the nearest-atom disagreement at small separation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem nearestAtomDistanceDisagreement_nonneg (r : ℝ) :
    0 ≤ nearestAtomDistanceDisagreement r := by
  rw [nearestAtomDistanceDisagreement]
  apply sub_nonneg.mpr
  unfold nearestAtomDistanceProbability
  rw [← probReal_univ (μ := law)]
  exact measureReal_mono (subset_univ _)

theorem nearestAtomDistanceDisagreement_ge_disk_bound {r : ℝ} (hr : 0 ≤ r) :
    (Real.pi / 4) * Real.exp (-(Real.pi*(3/2:ℝ)^2)) * (1 - Real.exp (-(Real.pi*r))) ≤
      nearestAtomDistanceDisagreement r := by
  rw [nearestAtomDistanceDisagreement_eq_integral]
  let B := ball (-1 : ℂ) (1/2)
  let h (z : ℂ) := Real.exp (-radialArea z) - sharedNearestDensity 0 (r : ℂ) z
  let c := Real.exp (-(Real.pi*(3/2:ℝ)^2)) * (1 - Real.exp (-(Real.pi*r)))
  have hInt : Integrable h volume :=
    integrable_exp_neg_radialArea_volume.sub (integrable_sharedNearestDensity 0 (r : ℂ))
  have hNonneg (z : ℂ) : 0 ≤ h z := by
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (sharedNearestUnionArea_bounds_near_origin hr z).1
  have hDom (z : ℂ) (hz : z ∈ B) : c ≤ h z := by
    have hDist : dist z (-1 : ℂ) < 1/2 := mem_ball.mp hz
    have hNorm : ‖z‖ ≤ 3/2 := by
      have h := dist_triangle z (-1 : ℂ) 0
      rw [dist_zero_right, dist_zero_right, norm_neg, norm_one] at h
      linarith only [h, hDist]
    have hRe : z.re ≤ -(1/2) := by
      have h := (le_abs_self _).trans (Complex.abs_re_le_norm (z - (-1 : ℂ)))
      rw [← dist_eq_norm, Complex.sub_re, Complex.neg_re, Complex.one_re] at h
      linarith only [hDist, h]
    let U := ball (0 : ℂ) (dist z 0) ∪ ball (r : ℂ) (dist z (r : ℂ))
    let A := (volume : Measure ℂ).real U
    have hFin : (volume : Measure ℂ) U ≠ ∞ := (isBounded_ball.union isBounded_ball).measure_lt_top.ne
    have hA : Real.pi*(dist z (r : ℂ))^2 ≤ A := by
      rw [← volumeReal_complex_ball (r : ℂ) dist_nonneg]
      exact measureReal_mono subset_union_right hFin
    have hSq := sq_dist_difference_complex 0 (r : ℂ) z
    rw [dist_comm (r : ℂ) z, dist_comm (0 : ℂ) z, dist_zero_right] at hSq
    simp only [Complex.norm_real, Real.norm_of_nonneg hr, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0),
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
      sub_zero, zero_mul, mul_zero, add_zero] at hSq
    have hSz : ‖z‖^2 + r ≤ (dist z (r : ℂ))^2 := by
      have h := mul_nonneg hr (sub_nonneg.mpr hRe)
      nlinarith only [hSq, h, sq_nonneg r]
    have hSum : radialArea z + Real.pi*r ≤ A := by
      rw [radialArea, ← mul_add]
      exact (mul_le_mul_of_nonneg_left hSz Real.pi_pos.le).trans hA
    have hE : Real.exp (-A) ≤ Real.exp (-radialArea z) * Real.exp (-(Real.pi*r)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hSum]
    have hG : Real.exp (-(Real.pi*(3/2:ℝ)^2)) ≤ Real.exp (-radialArea z) := by
      apply Real.exp_le_exp.mpr
      unfold radialArea
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hNorm) Real.pi_pos.le)
    have hP : 0 ≤ 1 - Real.exp (-(Real.pi*r)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hr)))
    change c ≤ Real.exp (-radialArea z) - Real.exp (-A)
    calc
      c ≤ Real.exp (-radialArea z) * (1 - Real.exp (-(Real.pi*r))) := mul_le_mul_of_nonneg_right hG hP
      _ ≤ _ := by rw [mul_sub, mul_one]; exact sub_le_sub_left hE _
  have hLower : (∫ _z in B, c) ≤ ∫ z in B, h z :=
    setIntegral_mono_on (integrableOn_const (μ := volume) measure_ball_lt_top.ne)
      hInt.integrableOn measurableSet_ball hDom
  change (Real.pi / 4) * Real.exp (-(Real.pi*(3/2:ℝ)^2)) * (1 - Real.exp (-(Real.pi*r))) ≤ ∫ z, h z
  have hConst : (∫ _z in B, c) =
      (Real.pi / 4) * Real.exp (-(Real.pi*(3/2:ℝ)^2)) * (1 - Real.exp (-(Real.pi*r))) := by
    rw [setIntegral_const, smul_eq_mul, show B = ball (-1 : ℂ) (1/2) from rfl, volumeReal_complex_ball _ (by norm_num)]
    unfold c
    ring
  rw [← hConst]
  exact hLower.trans (setIntegral_le_integral hInt (ae_of_all _ hNonneg))

theorem nearestAtomDistanceDisagreement_ge_linear {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    ((Real.pi / 4) * Real.exp (-(Real.pi*(3/2:ℝ)^2)) * (Real.pi/(1+Real.pi))) * r ≤
      nearestAtomDistanceDisagreement r := by
  let t := Real.pi*r
  have ht : 0 ≤ t := mul_nonneg Real.pi_pos.le hr
  have hOne : 0 < 1 + t := by linarith only [ht]
  have he : t / (1+t) ≤ 1 - Real.exp (-t) := by
    rw [Real.exp_neg]
    have h := one_div_le_one_div_of_le hOne (show 1+t ≤ Real.exp t by
      simpa only [add_comm] using Real.add_one_le_exp t)
    rw [one_div, one_div] at h
    have hEq : t / (1+t) = 1 - (1+t)⁻¹ := by
      field_simp [hOne.ne']
      ring
    rw [hEq]
    exact sub_le_sub_left h _
  have hLin : (Real.pi/(1+Real.pi))*r ≤ 1 - Real.exp (-t) := by
    have hB : t ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le hr₁
    calc
      _ = t/(1+Real.pi) := by unfold t; ring
      _ ≤ t/(1+t) := div_le_div_of_nonneg_left ht hOne (add_le_add le_rfl hB)
      _ ≤ _ := he
  calc
    _ = ((Real.pi / 4) * Real.exp (-(Real.pi*(3/2:ℝ)^2))) * ((Real.pi/(1+Real.pi))*r) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hLin (by positivity)).trans (nearestAtomDistanceDisagreement_ge_disk_bound hr)

end NHBandPoisson.PlanarPoissonSample
