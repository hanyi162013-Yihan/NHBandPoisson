module

public import NHBandPoisson.GaussianHolomorphicDisk
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The centered disk bound for a finite sum of Gaussian-weighted
squared moduli, with a fixed nonnegative prefactor. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

theorem ofReal_gaussianHolomorphicWeight_zero_le_diskIntegral {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a R : ℝ} (ha : 0≤a) (hR : 0<R) (hScale : a*R^2≤24) :
    ENNReal.ofReal (gaussianHolomorphicWeight a f 0)≤
      ENNReal.ofReal (gaussianHolomorphicDiskScale R)*
        ∫⁻ z in ball (0:ℂ) R, ENNReal.ofReal (gaussianHolomorphicWeight a f z) := by
  let ν := (volume : Measure ℂ).restrict (ball (0:ℂ) R)
  let g := gaussianHolomorphicWeight a f
  have hI : Integrable g ν :=
    ((continuous_gaussianHolomorphicWeight a hf.continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have h := (gaussianHolomorphic_variation_le_diskIntegral hf ha hR hScale
    (ζ := 0) (by simp only [norm_zero]; positivity)).1
  change g 0≤gaussianHolomorphicDiskScale R*(∫ z, g z ∂ν) at h
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (gaussianHolomorphicDiskScale_nonneg R),
    ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (gaussianHolomorphicWeight_nonneg _ _))]

theorem weighted_gaussianHolomorphicSum_zero_le_diskIntegral {I : Type*} [Fintype I]
    (f : I → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j)) (b : ℝ≥0∞)
    {a R : ℝ} (ha : 0≤a) (hR : 0<R) (hScale : a*R^2≤24) :
    b*(∑ j, ENNReal.ofReal (gaussianHolomorphicWeight a (f j) 0))≤
      ENNReal.ofReal (gaussianHolomorphicDiskScale R)*
        ∫⁻ z in ball (0:ℂ) R, b*(∑ j, ENNReal.ofReal (gaussianHolomorphicWeight a (f j) z)) := by
  let μ := (volume : Measure ℂ).restrict (ball (0:ℂ) R)
  let W (j : I) (z : ℂ) := ENNReal.ofReal (gaussianHolomorphicWeight a (f j) z)
  let C := ENNReal.ofReal (gaussianHolomorphicDiskScale R)
  have hW (j : I) : Measurable (W j) :=
    (continuous_gaussianHolomorphicWeight a (hf j).continuous).measurable.ennreal_ofReal
  change b*(∑ j, W j 0)≤C*(∫⁻ z, b*(∑ j, W j z) ∂μ)
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun j _ ↦ hW j)),
    lintegral_finsetSum _ (fun j _ ↦ hW j),← mul_assoc,mul_comm C b,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ ↦ ofReal_gaussianHolomorphicWeight_zero_le_diskIntegral (hf j) ha hR hScale)

end NHBandPoisson
