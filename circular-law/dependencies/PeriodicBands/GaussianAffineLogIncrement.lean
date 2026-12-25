module

public import PeriodicBands.GaussianAffineLogarithms

/-! # Every actual affine Gaussian row has a uniformly controlled log increment on its coefficient norm scale, including zero rows -/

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

def gaussianAffineLogIncrement (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E)
    (x : EuclideanSpace ℝ ι) : ℝ := Real.log ‖u + B x‖ - Real.log (gaussianAffineScale B u)

theorem gaussian_affine_log_increment_total (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    Integrable (gaussianAffineLogIncrement B u) μ ∧
      Integrable (fun x => gaussianAffineLogIncrement B u x ^ 2) μ ∧
      -(4 * (18 + Real.exp 1)) ≤ (∫ x, gaussianAffineLogIncrement B u x ∂μ) ∧
      (∫ x, gaussianAffineLogIncrement B u x ∂μ) ≤ 0 ∧
      (∫ x, gaussianAffineLogIncrement B u x ^ 2 ∂μ) ≤ 32 * (18 + Real.exp 1) := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  by_cases h : u ≠ 0 ∨ B ≠ 0
  · have hM := (gaussian_affine_scale_positive_iff B u).mpr h
    have hF := gaussian_affine_log_fluctuation_moments B u h
    have hLog := gaussian_affine_logarithms_C8 B u h
    have hAE : gaussianAffineLogFluctuation B u =ᵐ[μ] gaussianAffineLogIncrement B u := by
      filter_upwards [gaussian_affine_nonzero_ae B u h] with x hx
      exact Real.log_div (norm_ne_zero_iff.mpr hx) hM.ne'
    have hInt : Integrable (gaussianAffineLogIncrement B u) μ := hF.1.congr hAE
    have hIntSq : Integrable (fun x => gaussianAffineLogIncrement B u x ^ 2) μ :=
      hF.2.1.congr (hAE.mono (fun x hx => congrArg (fun t : ℝ => t ^ 2) hx))
    have hMean : (∫ x, gaussianAffineLogIncrement B u x ∂μ) =
        (∫ x, Real.log ‖u + B x‖ ∂μ) - Real.log (gaussianAffineScale B u) := by
      change (∫ x, Real.log ‖u + B x‖ - Real.log (gaussianAffineScale B u) ∂μ) = _
      rw [integral_sub (f := fun x => Real.log ‖u + B x‖)
        (g := fun _ => Real.log (gaussianAffineScale B u)) hLog.1 (integrable_const _), integral_const]
      simp [μ]
    refine ⟨hInt, hIntSq, ?_, ?_, ?_⟩
    · linarith [hLog.2.2.1]
    · linarith [hLog.2.2.2.1]
    · rw [← integral_congr_ae (hAE.mono (fun x hx => congrArg (fun t : ℝ => t ^ 2) hx))]
      exact hF.2.2.2
  · have hu : u = 0 := by tauto
    have hB : B = 0 := by tauto
    subst u
    subst B
    have hZero : gaussianAffineLogIncrement (0 : EuclideanSpace ℝ ι →L[ℝ] E) (0 : E) =
        (fun _ : EuclideanSpace ℝ ι => (0 : ℝ)) := by
      funext x
      simp [gaussianAffineLogIncrement, gaussianAffineScale, gaussianOperatorEnergy]
    rw [hZero]
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
    refine ⟨integrable_const _, integrable_const _, ?_, le_refl _, ?_⟩ <;> linarith [Real.exp_pos 1]

end PeriodicBands
