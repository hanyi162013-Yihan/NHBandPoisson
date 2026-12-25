module

public import PeriodicBands.GaussianAffineRelativeSmallBall
public import PeriodicBands.NegativeLogCutoff

/-! # The normalized affine Gaussian negative logarithm has a universal exponential tail -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_affine_negative_log_tail (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hNonzero : u ≠ 0 ∨ B ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
      {x | t ≤ negativeLog (‖u + B x‖ / gaussianAffineScale B u)} ≤
      (16 + Real.exp 1) * Real.exp (-t / 2) := by
  have hM : 0 < gaussianAffineScale B u := (gaussian_affine_scale_positive_iff B u).mpr hNonzero
  by_cases ht0 : t = 0
  · subst t
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by linarith [Real.exp_pos 1])
  have htPos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let δ := Real.exp (-t / 2)
  have hδ : 0 < δ := Real.exp_pos _
  have hδSq : δ ^ 2 = Real.exp (-t) := by
    dsimp only [δ]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hSub : {x : EuclideanSpace ℝ ι | t ≤ negativeLog (‖u + B x‖ / gaussianAffineScale B u)} ⊆
      {x | ‖u + B x‖ ≤ gaussianAffineScale B u * δ ^ 2} := by
    intro x hx
    change t ≤ negativeLog (‖u + B x‖ / gaussianAffineScale B u) at hx
    change ‖u + B x‖ ≤ gaussianAffineScale B u * δ ^ 2
    have hRatio : 0 < ‖u + B x‖ / gaussianAffineScale B u := by
      have hR0 : 0 ≤ ‖u + B x‖ / gaussianAffineScale B u := div_nonneg (norm_nonneg _) hM.le
      apply lt_of_le_of_ne hR0
      intro heq
      simp only [← heq, negativeLog, Real.log_zero, neg_zero, max_self] at hx
      linarith
    have hLog : Real.log (‖u + B x‖ / gaussianAffineScale B u) ≤ -t := by
      unfold negativeLog at hx
      rcases le_max_iff.mp hx with h | h <;> linarith
    have hExp := Real.exp_le_exp.mpr hLog
    rw [Real.exp_log hRatio] at hExp
    rw [hδSq]
    simpa only [mul_comm] using (div_le_iff₀ hM).mp hExp
  exact (measureReal_mono (h₂ := measure_ne_top _ _) hSub).trans
    (gaussian_affine_relative_power_smallBall B u hNonzero hδ)

end PeriodicBands
