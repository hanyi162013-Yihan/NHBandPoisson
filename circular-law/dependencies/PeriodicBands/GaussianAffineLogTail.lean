module

public import PeriodicBands.GaussianAffineNegativeLogTail
public import PeriodicBands.GaussianAffineUpperTail

/-! # The normalized affine Gaussian logarithm has a universal two-sided exponential tail -/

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

def gaussianAffineLogFluctuation (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E)
    (x : EuclideanSpace ℝ ι) : ℝ := Real.log (‖u + B x‖ / gaussianAffineScale B u)

theorem gaussian_affine_log_absolute_tail_C8 (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hNonzero : u ≠ 0 ∨ B ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {x | t ≤ |gaussianAffineLogFluctuation B u x|} ≤
      (17 + Real.exp 1) * Real.exp (-t / 2) := by
  have hM : 0 < gaussianAffineScale B u := (gaussian_affine_scale_positive_iff B u).mpr hNonzero
  by_cases ht0 : t = 0
  · subst t
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by linarith [Real.exp_pos 1])
  have htPos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hSub : {x : EuclideanSpace ℝ ι | t ≤ |gaussianAffineLogFluctuation B u x|} ⊆
      {x | t ≤ negativeLog (‖u + B x‖ / gaussianAffineScale B u)} ∪
        {x | gaussianAffineScale B u * Real.exp t ≤ ‖u + B x‖} := by
    intro x hx
    change t ≤ |Real.log (‖u + B x‖ / gaussianAffineScale B u)| at hx
    rcases le_abs.mp hx with h | h
    · right
      have hRatio : 0 < ‖u + B x‖ / gaussianAffineScale B u := by
        have hR0 : 0 ≤ ‖u + B x‖ / gaussianAffineScale B u := div_nonneg (norm_nonneg _) hM.le
        apply lt_of_le_of_ne hR0
        intro heq
        simp only [← heq, Real.log_zero] at h
        linarith
      have hExp := Real.exp_le_exp.mpr h
      rw [Real.exp_log hRatio] at hExp
      change gaussianAffineScale B u * Real.exp t ≤ ‖u + B x‖
      simpa only [mul_comm] using (le_div_iff₀ hM).mp hExp
    · left
      exact h.trans (le_max_right 0 _)
  have hLow := gaussian_affine_negative_log_tail B u hNonzero ht
  have hHigh := gaussian_affine_scale_upper_tail B u hNonzero t
  have hExp : Real.exp (-2 * t) ≤ Real.exp (-t / 2) := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (stdGaussian (EuclideanSpace ℝ ι)).real
        ({x | t ≤ negativeLog (‖u + B x‖ / gaussianAffineScale B u)} ∪
          {x | gaussianAffineScale B u * Real.exp t ≤ ‖u + B x‖}) :=
      measureReal_mono (h₂ := measure_ne_top _ _) hSub
    _ ≤ (stdGaussian (EuclideanSpace ℝ ι)).real {x | t ≤ negativeLog (‖u + B x‖ / gaussianAffineScale B u)} +
        (stdGaussian (EuclideanSpace ℝ ι)).real {x | gaussianAffineScale B u * Real.exp t ≤ ‖u + B x‖} :=
      measureReal_union_le _ _
    _ ≤ (16 + Real.exp 1) * Real.exp (-t / 2) + Real.exp (-2 * t) := add_le_add hLow hHigh
    _ ≤ _ := by nlinarith

end PeriodicBands
