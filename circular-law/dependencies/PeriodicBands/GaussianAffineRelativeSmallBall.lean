module

public import PeriodicBands.GaussianAffineSmallBall
public import PeriodicBands.GaussianAffineScale
public import PeriodicBands.SecondMomentNormTail

/-! # A universal power small ball at the actual affine Gaussian root second moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_affine_relative_power_smallBall (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hNonzero : u ≠ 0 ∨ B ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {x | ‖u + B x‖ ≤ gaussianAffineScale B u * δ ^ 2} ≤
      (16 + Real.exp 1) * δ := by
  let M := gaussianAffineScale B u
  let S := gaussianOperatorEnergy B
  have hM : 0 < M := (gaussian_affine_scale_positive_iff B u).mpr hNonzero
  have hS : 0 ≤ S := gaussian_operator_energy_nonneg B
  have hMsq : M ^ 2 = ‖u‖ ^ 2 + S := gaussian_affine_scale_square B u
  by_cases hδSmall : δ ≤ 1 / 2
  · by_cases hVar : M ^ 2 * δ ^ 2 ≤ S
    · have hSpos : 0 < gaussianOperatorEnergy B := lt_of_lt_of_le (by positivity : 0 < M ^ 2 * δ ^ 2) hVar
      have hRoot : M * δ ≤ Real.sqrt S :=
        (Real.le_sqrt (mul_nonneg hM.le hδ.le) hS).mpr (by simpa only [mul_pow] using hVar)
      have hBall := gaussian_affine_noise_scale_smallBall B u hSpos (v := M * δ ^ 2) (by positivity)
      calc
        _ ≤ Real.exp 1 * (M * δ ^ 2) / Real.sqrt S := hBall
        _ ≤ Real.exp 1 * δ := by
          apply (div_le_iff₀ (Real.sqrt_pos.mpr hSpos)).mpr
          have hMul := mul_le_mul_of_nonneg_left hRoot (mul_nonneg (Real.exp_pos 1).le hδ.le)
          nlinarith
        _ ≤ (16 + Real.exp 1) * δ := by nlinarith
    · have hVar' : S ≤ M ^ 2 * δ ^ 2 := le_of_not_ge hVar
      have hδSq : δ ^ 2 ≤ 1 / 4 := by nlinarith
      have hSQuarter : S ≤ M ^ 2 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hδSq (sq_nonneg M)]
      have hU : M / 2 ≤ ‖u‖ := by nlinarith [norm_nonneg u, sq_nonneg (‖u‖ - M / 2)]
      have hSub : {x : EuclideanSpace ℝ ι | ‖u + B x‖ ≤ M * δ ^ 2} ⊆
          {x | M / 4 ≤ ‖B x‖} := by
        intro x hx
        change ‖u + B x‖ ≤ M * δ ^ 2 at hx
        change M / 4 ≤ ‖B x‖
        have hTri : ‖u‖ ≤ ‖u + B x‖ + ‖B x‖ := by
          simpa only [add_neg_cancel_right, norm_neg] using norm_add_le (u + B x) (-B x)
        have hBound := mul_le_mul_of_nonneg_left hδSq hM.le
        nlinarith
      have hMono := measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ ι))
        (h₂ := measure_ne_top _ _) hSub
      have hTail := norm_tail_second_moment (stdGaussian (EuclideanSpace ℝ ι)) B
        (gaussian_operator_energy_moment B).1 (v := M / 4) (by positivity)
      rw [(gaussian_operator_energy_moment B).2] at hTail
      calc
        _ ≤ _ := hMono.trans hTail
        _ ≤ (M ^ 2 * δ ^ 2) / (M / 4) ^ 2 := div_le_div_of_nonneg_right hVar' (sq_nonneg _)
        _ = 16 * δ ^ 2 := by field_simp; ring
        _ ≤ 16 * δ := by nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]
        _ ≤ (16 + Real.exp 1) * δ := by nlinarith [Real.exp_pos 1]
  · calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ 2 * δ := by linarith
      _ ≤ (16 + Real.exp 1) * δ := by nlinarith [Real.exp_pos 1]

end PeriodicBands
