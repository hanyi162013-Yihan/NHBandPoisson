module

public import NHBandPoisson.SharedNearestGaussianFirstMoment

/-! For nearby centers the disagreement probability is at most
linear in their separation, with a quadratic error term. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set

namespace NHBandPoisson.PlanarPoissonSample

def nearestAtomDistanceDisagreement (r : ℝ) : ℝ :=
  1 - nearestAtomDistanceProbability r

theorem nearestAtomDistanceDisagreement_eq_integral (r : ℝ) :
    nearestAtomDistanceDisagreement r =
      ∫ z : ℂ, Real.exp (-radialArea z) - sharedNearestDensity 0 (r : ℂ) z := by
  rw [nearestAtomDistanceDisagreement, nearestAtomDistanceProbability_eq_integral,
    integral_sub integrable_exp_neg_radialArea_volume (integrable_sharedNearestDensity _ _),
    integral_exp_neg_radialArea_volume]

theorem sharedNearestUnionArea_bounds_near_origin {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    let A := volume.real (ball (0 : ℂ) (dist z 0) ∪ ball (r : ℂ) (dist z (r : ℂ)))
    radialArea z ≤ A ∧ A ≤ Real.pi*(‖z‖ + 2*r)^2 := by
  intro A
  let D := ball (0 : ℂ) (dist z 0) ∪ ball (r : ℂ) (dist z (r : ℂ))
  have h₀ : (volume : Measure ℂ).real (ball (0 : ℂ) (dist z 0)) = radialArea z := by
    rw [volumeReal_complex_ball 0 dist_nonneg, dist_zero_right, radialArea]
  have hD : D ⊆ ball (0 : ℂ) (‖z‖ + 2*r) := by
    intro w hw
    rcases hw with h | h
    · exact ball_subset_ball (by rw [dist_zero_right]; linarith only [hr]) h
    · have hb : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
      have h1 := dist_triangle w (r : ℂ) (0 : ℂ)
      have h2 := dist_triangle z (0 : ℂ) (r : ℂ)
      rw [dist_zero_right, dist_zero_right, hb] at h1
      rw [dist_zero_right, dist_zero_left, hb] at h2
      exact mem_ball_zero_iff.mpr (by linarith only [h1, h2, mem_ball.mp h])
  constructor
  · rw [← h₀]
    exact measureReal_mono subset_union_left
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hD))
  · rw [← volumeReal_complex_ball 0 (show 0 ≤ ‖z‖ + 2*r by positivity)]
    exact measureReal_mono hD

theorem exp_neg_radialArea_sub_sharedNearestDensity_le {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    Real.exp (-radialArea z) - sharedNearestDensity 0 (r : ℂ) z ≤
      4*Real.pi*r * (‖z‖ + r) * Real.exp (-radialArea z) := by
  let A := volume.real (ball (0 : ℂ) (dist z 0) ∪ ball (r : ℂ) (dist z (r : ℂ)))
  let R := radialArea z
  have hA : A ≤ Real.pi*(‖z‖ + 2*r)^2 := (sharedNearestUnionArea_bounds_near_origin hr z).2
  have hDiff : A - R ≤ 4*Real.pi*r * (‖z‖ + r) := by
    have hEq : Real.pi*(‖z‖ + 2*r)^2 = R + 4*Real.pi*r * (‖z‖ + r) := by unfold R radialArea; ring
    linarith only [hA, hEq]
  have hExp := Real.add_one_le_exp (-(A - R))
  change Real.exp (-R) - Real.exp (-A) ≤ _
  rw [show -A = -(A - R) + -R by ring, Real.exp_add, ← one_sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hDiff, hExp]) (Real.exp_nonneg _)

theorem nearestAtomDistanceDisagreement_le {r : ℝ} (hr : 0 ≤ r) :
    nearestAtomDistanceDisagreement r ≤ 2*Real.pi*r + 4*Real.pi*r^2 := by
  rw [nearestAtomDistanceDisagreement_eq_integral]
  let G (z : ℂ) := Real.exp (-radialArea z)
  have hG : Integrable G volume := integrable_exp_neg_radialArea_volume
  have hU := integral_norm_exp_neg_radialArea
  have hInt : Integrable (fun z : ℂ ↦ 4*Real.pi*r * (‖z‖*G z + r*G z)) volume :=
    (hU.1.add (hG.const_mul r)).const_mul _
  have h := integral_mono (hG.sub (integrable_sharedNearestDensity 0 (r : ℂ))) hInt (fun z ↦ by
    have he : 4*Real.pi*r * (‖z‖*G z + r*G z) = 4*Real.pi*r * (‖z‖+r)*G z := by ring
    rw [he]
    exact exp_neg_radialArea_sub_sharedNearestDensity_le hr z)
  apply h.trans
  rw [integral_const_mul, integral_add hU.1 (hG.const_mul r), integral_const_mul,
    hU.2, show (∫ z, G z) = 1 from integral_exp_neg_radialArea_volume]
  ring_nf
  exact le_rfl

end NHBandPoisson.PlanarPoissonSample
