module

public import PeriodicBands.GaussianAffineLogMoments
public import PeriodicBands.GaussianAffineNonzero
public import EllipticLaw.Section4.MixedLogJensen

/-! # Lemma C.3, equation (C.8): actual affine Gaussian logarithms and their mean and square bounds -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_affine_logarithms_C8 (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hNonzero : u ≠ 0 ∨ B ≠ 0) :
    Integrable (fun x => Real.log ‖u + B x‖) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      Integrable (fun x => gaussianAffineLogFluctuation B u x ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      Real.log (gaussianAffineScale B u) - 4 * (18 + Real.exp 1) ≤
        (∫ x, Real.log ‖u + B x‖ ∂stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, Real.log ‖u + B x‖ ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        Real.log (gaussianAffineScale B u) ∧
      (∫ x, gaussianAffineLogFluctuation B u x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        32 * (18 + Real.exp 1) := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  have hM : 0 < gaussianAffineScale B u := (gaussian_affine_scale_positive_iff B u).mpr hNonzero
  have hF := gaussian_affine_log_fluctuation_moments B u hNonzero
  have hNon := gaussian_affine_nonzero_ae B u hNonzero
  have hAE : (fun x => Real.log ‖u + B x‖) =ᵐ[μ]
      (fun x => gaussianAffineLogFluctuation B u x + Real.log (gaussianAffineScale B u)) := by
    filter_upwards [hNon] with x hx
    rw [gaussianAffineLogFluctuation, Real.log_div (norm_ne_zero_iff.mpr hx) hM.ne']
    ring
  have hInt : Integrable (fun x => Real.log ‖u + B x‖) μ :=
    (hF.1.add (integrable_const _)).congr hAE.symm
  have hMean : (∫ x, Real.log ‖u + B x‖ ∂μ) =
      (∫ x, gaussianAffineLogFluctuation B u x ∂μ) + Real.log (gaussianAffineScale B u) := by
    rw [integral_congr_ae hAE,
      integral_add (f := gaussianAffineLogFluctuation B u) (g := fun _ => Real.log (gaussianAffineScale B u))
        hF.1 (integrable_const _), integral_const]
    simp [μ]
  have hLower := integral_mono hF.1.neg hF.1.abs (fun x => neg_le_abs (gaussianAffineLogFluctuation B u x))
  change (∫ x, -gaussianAffineLogFluctuation B u x ∂μ) ≤
    ∫ x, |gaussianAffineLogFluctuation B u x| ∂μ at hLower
  rw [integral_neg] at hLower
  have hLogSq : Integrable (fun x => Real.log (‖u + B x‖ ^ 2)) μ := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hInt.const_mul 2
  have hPos : ∀ᵐ x ∂μ, 0 < ‖u + B x‖ ^ 2 := hNon.mono (fun x hx => sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hJ := (EllipticLaw.Section4.integral_log_jensen μ (fun x => ‖u + B x‖ ^ 2)
    (gaussian_affine_operator_energy_moment B u).1 hLogSq hPos).2
  rw [gaussian_affine_scale_actual_second_moment B u] at hJ
  simp_rw [Real.log_pow, Nat.cast_ofNat] at hJ
  rw [integral_const_mul] at hJ
  refine ⟨hInt, hF.2.1, ?_, ?_, hF.2.2.2⟩
  · linarith [hF.2.2.1]
  · linarith

end PeriodicBands
