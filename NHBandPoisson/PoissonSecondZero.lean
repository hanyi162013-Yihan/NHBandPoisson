module

public import Mathlib.Analysis.Complex.Schwarz
public import NHBandPoisson.PoissonMarkSpectral

/-! Section 7.2, Step 5. A second zero forces a small derivative.
We apply Schwarz to the derivative and then the mean value inequality
to the first-order remainder. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem poisson_second_zero_derivative {H : ℂ → ℂ} {z w : ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hne : w ≠ z) (hw : w ∈ ball z ρ) (he : H w = H z)
    (ha : AnalyticOnNhd ℂ H (ball z ρ))
    (hb : ∀ v ∈ ball z ρ, ‖deriv H v‖ ≤ M) :
    ‖deriv H z‖ ≤ 2 * M / ρ * dist w z := by
  let d := deriv H z
  let G (v : ℂ) := H v - v * d
  have hm : MapsTo (deriv H) (ball z ρ) (closedBall d (2 * M)) := by
    intro v hv
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hb v hv) (hb z (mem_ball_self hρ))).trans_eq
      (two_mul _).symm)
  have hd (v : ℂ) (hv : v ∈ closedBall z (dist w z)) :
      HasDerivAt G (deriv H v - d) v := by
    have h : v ∈ ball z ρ := lt_of_le_of_lt (mem_closedBall.mp hv) (mem_ball.mp hw)
    simpa only [one_mul] using! (ha v h).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' v).mul_const d)
  have hsmall (v : ℂ) (hv : v ∈ closedBall z (dist w z)) :
      ‖deriv G v‖ ≤ 2 * M / ρ * dist w z := by
    have h : v ∈ ball z ρ := lt_of_le_of_lt (mem_closedBall.mp hv) (mem_ball.mp hw)
    rw [(hd v hv).deriv,← dist_eq_norm]
    have hM := (norm_nonneg _).trans (hb z (mem_ball_self hρ))
    exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball ha.deriv.differentiableOn hm h).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hv) (by positivity))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun v hv ↦ (hd v hv).differentiableAt) hsmall (convex_closedBall _ _)
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  rw [show G w - G z = d * (z - w) by unfold G; rw [he]; ring,
    norm_mul, norm_sub_rev z w] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

/-- No logarithmic factor occurs when the lower and upper derivative
bounds have the same scale. -/
theorem poisson_second_zero_exclusion {H : ℂ → ℂ} {z w : ℂ} {ρ r M m : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hr : 2 * r ≤ ρ) (hscale : 4 * M * r < m * ρ)
    (hne : w ≠ z) (hw : dist w z < 2 * r) (he : H w = H z)
    (ha : AnalyticOnNhd ℂ H (ball z ρ)) (hl : m ≤ ‖deriv H z‖)
    (hb : ∀ v ∈ ball z ρ, ‖deriv H v‖ ≤ M) : False := by
  have h := hl.trans (poisson_second_zero_derivative hρ hne (hw.trans_le hr) he ha hb)
  rw [div_mul_eq_mul_div] at h
  have h' := (le_div_iff₀ hρ).mp h
  nlinarith only [h', hscale, mul_lt_mul_of_pos_left hw hM]

end NHBandPoisson
