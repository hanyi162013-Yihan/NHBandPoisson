module

public import PeriodicBands.GaussianAffineLogarithms
public import EllipticLaw.Appendix.LogResamplingMoments

/-! # Every affine Gaussian log norm has a universal two-replica resampling exponential moment, including the zero map -/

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

theorem gaussian_affine_log_resampling (B : EuclideanSpace ℝ ι →L[ℝ] E) (u : E) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Real.exp ((1 / 8) * |Real.log ‖u + B p.1‖ - Real.log ‖u + B p.2‖|)) (μ.prod μ) ∧
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.exp ((1 / 8) * |Real.log ‖u + B p.1‖ - Real.log ‖u + B p.2‖|) ∂μ.prod μ) ≤ 18 + Real.exp 1 := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  by_cases hNonzero : u ≠ 0 ∨ B ≠ 0
  · have hMom := gaussian_affine_log_exponential_moment B u hNonzero
    have hNon := gaussian_affine_nonzero_ae B u hNonzero
    have hFirst : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        Real.exp (|gaussianAffineLogFluctuation B u p.1| / 4)) (μ.prod μ) := hMom.1.comp_fst μ
    have hSecond : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        Real.exp (|gaussianAffineLogFluctuation B u p.2| / 4)) (μ.prod μ) := hMom.1.comp_snd μ
    have hRight : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        (Real.exp (|gaussianAffineLogFluctuation B u p.1| / 4) +
          Real.exp (|gaussianAffineLogFluctuation B u p.2| / 4)) / 2) (μ.prod μ) :=
      (hFirst.add hSecond).div_const 2
    have hDom : ∀ᵐ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ∂μ.prod μ,
        Real.exp ((1 / 8) * |Real.log ‖u + B p.1‖ - Real.log ‖u + B p.2‖|) ≤
          (Real.exp (|gaussianAffineLogFluctuation B u p.1| / 4) +
            Real.exp (|gaussianAffineLogFluctuation B u p.2| / 4)) / 2 := by
      filter_upwards [(measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hNon,
        (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hNon] with p h1 h2
      have hM := (gaussian_affine_scale_positive_iff B u).mpr hNonzero
      have hDiff : Real.log ‖u + B p.1‖ - Real.log ‖u + B p.2‖ =
          gaussianAffineLogFluctuation B u p.1 - gaussianAffineLogFluctuation B u p.2 := by
        rw [gaussianAffineLogFluctuation, gaussianAffineLogFluctuation,
          Real.log_div (norm_ne_zero_iff.mpr h1) hM.ne', Real.log_div (norm_ne_zero_iff.mpr h2) hM.ne']
        ring
      rw [hDiff]
      have h := EllipticLaw.exp_abs_sub_le_half_exp_double_abs (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (gaussianAffineLogFluctuation B u p.1) (gaussianAffineLogFluctuation B u p.2)
      have hRate (v : ℝ) : 2 * (1 / 8 : ℝ) * |v| = |v| / 4 := by ring
      simpa only [hRate] using h
    have hInt : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        Real.exp ((1 / 8) * |Real.log ‖u + B p.1‖ - Real.log ‖u + B p.2‖|)) (μ.prod μ) :=
      hRight.mono_nonneg (by fun_prop) (ae_of_all _ (fun _ => (Real.exp_pos _).le)) hDom
    refine ⟨hInt, ?_⟩
    have hMean := integral_mono_ae hInt hRight hDom
    rw [integral_div] at hMean
    rw [integral_add
      (f := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => Real.exp (|gaussianAffineLogFluctuation B u p.1| / 4))
      (g := fun p => Real.exp (|gaussianAffineLogFluctuation B u p.2| / 4)) hFirst hSecond] at hMean
    have hFst : (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.exp (|gaussianAffineLogFluctuation B u p.1| / 4) ∂μ.prod μ) =
        ∫ x, Real.exp (|gaussianAffineLogFluctuation B u x| / 4) ∂μ :=
      EllipticLaw.integral_comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
        (g := fun x => Real.exp (|gaussianAffineLogFluctuation B u x| / 4))
        hMom.1.aestronglyMeasurable
    have hSnd : (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.exp (|gaussianAffineLogFluctuation B u p.2| / 4) ∂μ.prod μ) =
        ∫ x, Real.exp (|gaussianAffineLogFluctuation B u x| / 4) ∂μ :=
      EllipticLaw.integral_comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
        (g := fun x => Real.exp (|gaussianAffineLogFluctuation B u x| / 4))
        hMom.1.aestronglyMeasurable
    rw [hFst, hSnd] at hMean
    linarith [hMom.2]
  · have hu : u = 0 := by tauto
    have hB : B = 0 := by tauto
    subst u
    subst B
    simp only [ContinuousLinearMap.zero_apply, zero_add, norm_zero, Real.log_zero,
      sub_self, abs_zero, mul_zero, Real.exp_zero]
    exact ⟨integrable_const _, by simp; linarith [Real.exp_pos 1]⟩

end PeriodicBands
