module

public import NHBandPoisson.SharedNearestSymmetricDiskGeometry
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The shared-nearest probability is asymptotic to one half times the
Gaussian separation factor. The disk overlap vanishes at each fixed
candidate position relative to the midpoint. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def scaledSharedNearestDensity (R : ℝ) (z : ℂ) : ℝ :=
  Real.exp (2 * Real.pi * R^2) * sharedNearestDensity ((-R : ℝ) : ℂ) (R : ℂ) z

theorem measurable_scaledSharedNearestDensity (R : ℝ) : Measurable (scaledSharedNearestDensity R) :=
  measurable_const.mul (measurable_sharedNearestDensity _ _)

theorem scaledSharedNearestDensity_eq_exp_overlap (R : ℝ) (z : ℂ) :
    scaledSharedNearestDensity R z =
      Real.exp (volume.real (symmetricNearestDiskOverlap R z) - 2 * radialArea z) := by
  let B := ball ((-R : ℝ) : ℂ) (dist z ((-R : ℝ) : ℂ))
  let D := ball (R : ℂ) (dist z (R : ℂ))
  have h := measureReal_union_add_inter (μ := (volume : Measure ℂ)) (s := B) (t := D)
    measurableSet_ball measure_ball_lt_top.ne measure_ball_lt_top.ne
  have hArea : volume.real B + volume.real D = 2 * radialArea z + 2 * Real.pi * R^2 := by
    change volume.real (ball ((-R : ℝ) : ℂ) (dist z ((-R : ℝ) : ℂ))) +
      volume.real (ball (R : ℂ) (dist z (R : ℂ))) = _
    rw [volumeReal_complex_ball _ dist_nonneg, volumeReal_complex_ball _ dist_nonneg,
      sq_dist_complex_ofReal, sq_dist_complex_ofReal, radialArea]
    ring
  rw [hArea] at h
  change Real.exp (2 * Real.pi * R^2) * Real.exp (-volume.real (B ∪ D)) =
    Real.exp (volume.real (B ∩ D) - 2 * radialArea z)
  rw [← Real.exp_add]
  congr 1
  linarith only [h]

theorem scaledSharedNearestDensity_nonneg (R : ℝ) (z : ℂ) : 0 ≤ scaledSharedNearestDensity R z := by
  rw [scaledSharedNearestDensity_eq_exp_overlap]
  positivity

theorem scaledSharedNearestDensity_le (R : ℝ) (z : ℂ) :
    scaledSharedNearestDensity R z ≤ Real.exp (-radialArea z) := by
  rw [scaledSharedNearestDensity_eq_exp_overlap]
  exact Real.exp_le_exp.mpr (by linarith only [volumeReal_symmetricNearestDiskOverlap_le_radialArea R z])

theorem tendsto_scaledSharedNearestDensity (z : ℂ) :
    Tendsto (fun R ↦ scaledSharedNearestDensity R z) atTop (𝓝 (Real.exp (-(2 * radialArea z)))) := by
  have h := (tendsto_volumeReal_symmetricNearestDiskOverlap z).sub_const (2 * radialArea z)
  rw [zero_sub] at h
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp h
  exact hExp.congr (fun R ↦ (scaledSharedNearestDensity_eq_exp_overlap R z).symm)

theorem tendsto_integral_scaledSharedNearestDensity :
    Tendsto (fun R ↦ ∫ z, scaledSharedNearestDensity R z) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℂ))
    (fun z ↦ Real.exp (-radialArea z))
    (Eventually.of_forall fun R ↦ (measurable_scaledSharedNearestDensity R).aestronglyMeasurable)
    (Eventually.of_forall fun R ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (scaledSharedNearestDensity_nonneg R z)]
      exact scaledSharedNearestDensity_le R z)
    integrable_exp_neg_radialArea_volume (ae_of_all _ tendsto_scaledSharedNearestDensity)
  rw [(integral_exp_neg_smul_radialArea_volume (s := 2) (by norm_num)).2] at h
  simpa only [one_div] using h

theorem integral_scaledSharedNearestDensity_eq {R : ℝ} (hR : 0 ≤ R) :
    (∫ z, scaledSharedNearestDensity R z) = Real.exp (2 * Real.pi * R^2) * nearestAtomDistanceProbability (2 * R) := by
  unfold scaledSharedNearestDensity
  rw [integral_const_mul, ← nearestAtomAt_eq_probability_eq_integral, nearestAtomAt_eq_probability_eq_of_distance]
  have hD : dist ((-R : ℝ) : ℂ) (R : ℂ) = 2 * R := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (by linarith only [hR])]
    ring
  rw [hD, nearestAtomDistanceProbability]

theorem tendsto_exp_pi_mul_sq_half_mul_nearestAtomDistanceProbability :
    Tendsto (fun r : ℝ ↦ Real.exp (Real.pi * r^2 / 2) * nearestAtomDistanceProbability r) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_integral_scaledSharedNearestDensity.comp
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  change (∫ z, scaledSharedNearestDensity (r / 2) z) = _
  rw [integral_scaledSharedNearestDensity_eq (by positivity : 0 ≤ r / 2),
    show 2 * (r / 2) = r by ring,
    show 2 * Real.pi * (r / 2)^2 = Real.pi * r^2 / 2 by ring]

end NHBandPoisson.PlanarPoissonSample
