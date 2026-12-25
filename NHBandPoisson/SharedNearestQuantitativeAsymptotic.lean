module

public import NHBandPoisson.SharedNearestGaussianMoment

/-! A cubic Gaussian moment bounds the error in the prefactor and in
the conditional midpoint law by explicit inverse-distance terms. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem scaledSharedNearestDensity_sub_nonneg (R : ℝ) (z : ℂ) :
    0 ≤ scaledSharedNearestDensity R z - Real.exp (-(2 * radialArea z)) := by
  rw [scaledSharedNearestDensity_eq_exp_overlap, sub_nonneg]
  have h : 0 ≤ volume.real (symmetricNearestDiskOverlap R z) := measureReal_nonneg
  exact Real.exp_le_exp.mpr (by linarith only [h])

theorem scaledSharedNearestDensity_sub_le {R : ℝ} (hR : 0 < R) (z : ℂ) :
    scaledSharedNearestDensity R z - Real.exp (-(2 * radialArea z)) ≤
      (2 / R) * (‖z‖^3 * Real.exp (-radialArea z)) := by
  let A := volume.real (symmetricNearestDiskOverlap R z)
  let t := radialArea z
  have hA₀ : 0 ≤ A := measureReal_nonneg
  have hA : A ≤ 2 * ‖z‖^3 / R := volumeReal_symmetricNearestDiskOverlap_le_inv hR z
  have hA' : A ≤ t := volumeReal_symmetricNearestDiskOverlap_le_radialArea R z
  rw [scaledSharedNearestDensity_eq_exp_overlap]
  change Real.exp (A - 2 * t) - Real.exp (-(2 * t)) ≤ _
  have hRewrite : Real.exp (A - 2 * t) - Real.exp (-(2 * t)) =
      Real.exp (A - 2 * t) * (1 - Real.exp (-A)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show (A - 2 * t) + -A = -(2 * t) by ring]
  have hExp : 1 - Real.exp (-A) ≤ A := by
    have h := Real.add_one_le_exp (-A)
    linarith only [h]
  have hMono : Real.exp (A - 2 * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by linarith only [hA'])
  rw [hRewrite]
  calc
    _ ≤ A * Real.exp (A - 2 * t) := by rw [mul_comm A]; exact mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)
    _ ≤ (2 * ‖z‖^3 / R) * Real.exp (-t) :=
      mul_le_mul hA hMono (Real.exp_nonneg _) (hA₀.trans hA)
    _ = _ := by unfold t; ring

theorem integral_scaledSharedNearestDensity_error {R : ℝ} (hR : 0 < R) :
    0 ≤ (∫ z, scaledSharedNearestDensity R z) - 1/2 ∧
      (∫ z, scaledSharedNearestDensity R z) - 1/2 ≤ 3 / (2 * Real.pi * R) := by
  let f := scaledSharedNearestDensity R
  let g (z : ℂ) := Real.exp (-(2 * radialArea z))
  let k (z : ℂ) := ‖z‖^3 * Real.exp (-radialArea z)
  have hF : Integrable f volume := integrable_scaledSharedNearestDensity R
  have hG : Integrable g volume := (integral_exp_neg_smul_radialArea_volume (s := 2) (by norm_num)).1
  have hg : (∫ z, g z) = 1/2 := by
    simpa only [g, one_div] using (integral_exp_neg_smul_radialArea_volume (s := 2) (by norm_num)).2
  have hEq : (∫ z, f z - g z) = (∫ z, f z) - 1/2 := by rw [integral_sub hF hG, hg]
  rw [← hEq]
  refine ⟨integral_nonneg (scaledSharedNearestDensity_sub_nonneg R), ?_⟩
  have h := integral_mono (hF.sub hG) (integral_cubic_norm_exp_neg_radialArea.1.const_mul (2 / R))
    (scaledSharedNearestDensity_sub_le hR)
  change (∫ z, f z - g z) ≤ ∫ z, (2 / R) * k z at h
  rw [integral_const_mul, show (∫ z, k z) = 3 / (4 * Real.pi) from integral_cubic_norm_exp_neg_radialArea.2] at h
  exact h.trans_eq (by ring)

theorem exp_pi_mul_sq_half_mul_nearestAtomDistanceProbability_error {r : ℝ} (hr : 0 < r) :
    0 ≤ Real.exp (Real.pi * r^2 / 2) * nearestAtomDistanceProbability r - 1/2 ∧
      Real.exp (Real.pi * r^2 / 2) * nearestAtomDistanceProbability r - 1/2 ≤ 3 / (Real.pi * r) := by
  have h := integral_scaledSharedNearestDensity_error (R := r / 2) (by positivity)
  rw [integral_scaledSharedNearestDensity_eq (by positivity : 0 ≤ r / 2),
    show 2 * (r / 2) = r by ring,
    show 2 * Real.pi * (r / 2)^2 = Real.pi * r^2 / 2 by ring,
    show 2 * Real.pi * (r / 2) = Real.pi * r by ring] at h
  exact h

end NHBandPoisson.PlanarPoissonSample
