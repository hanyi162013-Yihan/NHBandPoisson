module

public import PeriodicBands.GaussianAffineScale
public import PeriodicBands.SecondMomentNormTail

/-! # The upper Gaussian norm tail at its literal root second moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_affine_scale_upper_tail (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hNonzero : u ≠ 0 ∨ B ≠ 0) (t : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
      {x | gaussianAffineScale B u * Real.exp t ≤ ‖u + B x‖} ≤ Real.exp (-2 * t) := by
  have hM : 0 < gaussianAffineScale B u := (gaussian_affine_scale_positive_iff B u).mpr hNonzero
  have hTail := norm_tail_second_moment (stdGaussian (EuclideanSpace ℝ ι)) (fun x => u + B x)
    (gaussian_affine_operator_energy_moment B u).1 (v := gaussianAffineScale B u * Real.exp t) (by positivity)
  rw [gaussian_affine_scale_actual_second_moment B u] at hTail
  have hRatio : gaussianAffineScale B u ^ 2 / (gaussianAffineScale B u * Real.exp t) ^ 2 = Real.exp (-2 * t) := by
    rw [mul_pow]
    have hM0 := hM.ne'
    rw [div_mul_eq_div_mul_one_div, div_self (pow_ne_zero 2 hM0), one_mul, one_div,
      ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  exact hTail.trans_eq hRatio

end PeriodicBands
