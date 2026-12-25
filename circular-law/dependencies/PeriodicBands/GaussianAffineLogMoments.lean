module

public import PeriodicBands.GaussianAffineLogTail
public import PeriodicBands.ExponentialTailExpMoment
public import PeriodicBands.AbsoluteExponentialMomentBudget

/-! # Universal exponential and square moments of the actual normalized affine Gaussian logarithm -/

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

theorem gaussian_affine_log_exponential_moment (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hNonzero : u ≠ 0 ∨ B ≠ 0) :
    Integrable (fun x => Real.exp (|gaussianAffineLogFluctuation B u x| / 4))
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, Real.exp (|gaussianAffineLogFluctuation B u x| / 4) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        18 + Real.exp 1 := by
  have h := exponential_tail_exponential_moment (stdGaussian (EuclideanSpace ℝ ι))
    (fun x => |gaussianAffineLogFluctuation B u x|) (by unfold gaussianAffineLogFluctuation; fun_prop)
    (C := 17 + Real.exp 1) (a := 1 / 2) (by linarith [Real.exp_pos 1]) (by norm_num)
    (fun t ht => by
      have hRate : -(1 / 2 : ℝ) * t = -t / 2 := by ring
      rw [hRate]
      exact gaussian_affine_log_absolute_tail_C8 B u hNonzero ht)
  have hRate (v : ℝ) : (1 / 2 : ℝ) * v / 2 = v / 4 := by ring
  simp_rw [hRate] at h
  exact ⟨h.1, by linarith [h.2]⟩

theorem gaussian_affine_log_fluctuation_moments (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hNonzero : u ≠ 0 ∨ B ≠ 0) :
    Integrable (gaussianAffineLogFluctuation B u) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      Integrable (fun x => gaussianAffineLogFluctuation B u x ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, |gaussianAffineLogFluctuation B u x| ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ 4 * (18 + Real.exp 1) ∧
      (∫ x, gaussianAffineLogFluctuation B u x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ 32 * (18 + Real.exp 1) := by
  have h := gaussian_affine_log_exponential_moment B u hNonzero
  exact absolute_moments_of_fourth_scale_exponential (stdGaussian (EuclideanSpace ℝ ι))
    (gaussianAffineLogFluctuation B u) (by unfold gaussianAffineLogFluctuation; fun_prop) h.1 h.2

end PeriodicBands
