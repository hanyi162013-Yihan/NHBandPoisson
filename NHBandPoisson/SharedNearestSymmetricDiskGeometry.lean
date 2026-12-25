module

public import NHBandPoisson.SharedNearestGaussianBounds
public import NHBandPoisson.PlanarRectangleLayer

/-! In symmetric center coordinates the overlap of the two competitor
disks lies inside a fixed disk and an increasingly narrow vertical strip. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def symmetricNearestDiskOverlap (R : ℝ) (z : ℂ) : Set ℂ :=
  ball ((-R : ℝ) : ℂ) (dist z ((-R : ℝ) : ℂ)) ∩ ball (R : ℂ) (dist z (R : ℂ))

theorem sq_dist_complex_ofReal (z : ℂ) (r : ℝ) :
    dist z (r : ℂ)^2 = ‖z‖^2 - 2*r*z.re + r^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

theorem norm_sq_lt_of_mem_symmetricNearestDiskOverlap {R : ℝ} {z w : ℂ}
    (hw : w ∈ symmetricNearestDiskOverlap R z) : ‖w‖^2 < ‖z‖^2 := by
  have hL := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (mem_ball.mp hw.1)
  have hR := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (mem_ball.mp hw.2)
  rw [sq_dist_complex_ofReal, sq_dist_complex_ofReal] at hL hR
  linarith only [hL, hR]

theorem symmetricNearestDiskOverlap_subset_ball (R : ℝ) (z : ℂ) :
    symmetricNearestDiskOverlap R z ⊆ ball 0 ‖z‖ :=
  fun _ hw ↦ mem_ball_zero_iff.mpr
    ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_lt_of_mem_symmetricNearestDiskOverlap hw))

theorem volumeReal_symmetricNearestDiskOverlap_le_radialArea (R : ℝ) (z : ℂ) :
    volume.real (symmetricNearestDiskOverlap R z) ≤ radialArea z := by
  refine (measureReal_mono (symmetricNearestDiskOverlap_subset_ball R z) measure_ball_lt_top.ne).trans_eq ?_
  exact volumeReal_complex_ball 0 (norm_nonneg z)

theorem volumeReal_symmetricNearestDiskOverlap_le_inv {R : ℝ} (hR : 0 < R) (z : ℂ) :
    volume.real (symmetricNearestDiskOverlap R z) ≤ 2 * ‖z‖^3 / R := by
  let d := ‖z‖^2 / (2*R)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let B := planarClosedRectangle (z.re - d) (z.re + d) (-‖z‖) ‖z‖
  have hSub : symmetricNearestDiskOverlap R z ⊆ B := by
    intro w hw
    have hL := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (mem_ball.mp hw.1)
    have hU := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (mem_ball.mp hw.2)
    rw [sq_dist_complex_ofReal, sq_dist_complex_ofReal] at hL hU
    have hUpper : w.re - z.re ≤ d := (le_div_iff₀ (by positivity : 0 < 2*R)).mpr (by
      nlinarith only [hL, sq_nonneg ‖w‖])
    have hLower : z.re - w.re ≤ d := (le_div_iff₀ (by positivity : 0 < 2*R)).mpr (by
      nlinarith only [hU, sq_nonneg ‖w‖])
    have hIm := (Complex.abs_im_le_norm w).trans (mem_ball_zero_iff.mp ((symmetricNearestDiskOverlap_subset_ball R z) hw)).le
    exact mem_planarClosedRectangle.mpr ⟨⟨by linarith only [hLower], by linarith only [hUpper]⟩, abs_le.mp hIm⟩
  have hVol : volume B = ENNReal.ofReal ((z.re + d - (z.re - d)) * (‖z‖ - (-‖z‖))) :=
    volume_planarClosedRectangle (by linarith only [hd]) (by linarith only [norm_nonneg z])
  refine (measureReal_mono hSub (hVol ▸ ENNReal.ofReal_ne_top)).trans_eq ?_
  have hW : 0 ≤ z.re + d - (z.re - d) := by linarith only [hd]
  have hH : 0 ≤ ‖z‖ - (-‖z‖) := by linarith only [norm_nonneg z]
  rw [measureReal_def, hVol, ENNReal.toReal_ofReal (mul_nonneg hW hH)]
  dsimp only [d]
  field_simp [hR.ne']
  <;> ring

theorem tendsto_volumeReal_symmetricNearestDiskOverlap (z : ℂ) :
    Tendsto (fun R : ℝ ↦ volume.real (symmetricNearestDiskOverlap R z)) atTop (𝓝 0) := by
  have hU : Tendsto (fun R : ℝ ↦ 2 * ‖z‖^3 / R) atTop (𝓝 0) := by
    simpa only [division_def, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0)).const_mul (2 * ‖z‖^3)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ volumeReal_symmetricNearestDiskOverlap_le_inv hR z) hU

end NHBandPoisson.PlanarPoissonSample
