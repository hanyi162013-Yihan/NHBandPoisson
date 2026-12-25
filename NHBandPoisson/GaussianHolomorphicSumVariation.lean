module

public import NHBandPoisson.GaussianHolomorphicMixture
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The centered variation estimate for a finite weighted sum of
Gaussian-weighted squared holomorphic functions. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem weighted_gaussianHolomorphicSum_variation {I : Type*} [Fintype I]
    (f : I → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j)) (b : ℝ≥0∞)
    {a R : ℝ} (ha : 0≤a) (hR : 0<R) (hScale : a*R^2≤24) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D (w : ℂ) := b*(∑ j, ENNReal.ofReal (gaussianHolomorphicWeight a (f j) w))
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*gaussianHolomorphicDiskScale R)*∫⁻ w in ball (0:ℂ) R,D w
    D ζ≤D 0+E ∧ D 0≤D ζ+E := by
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  have hM : Measurable (fun p : I × ℂ ↦ f p.1 p.2) :=
    measurable_from_prod_countable_right (fun i ↦ (hf i).continuous.measurable)
  have hEq (w : ℂ) : gaussianHolomorphicMixture (Measure.count : Measure I) (fun _ ↦ b)
      (fun _ ↦ a) f w=b*(∑ j,ENNReal.ofReal (gaussianHolomorphicWeight a (f j) w)) := by
    rw [gaussianHolomorphicMixture,lintegral_count,tsum_fintype,Finset.mul_sum]
  have h := (gaussianHolomorphicMixture_variation_of_diskIntegral (Measure.count : Measure I)
    (fun _ ↦ b) (fun _ ↦ a) f measurable_const measurable_const hM hf (fun _ ↦ ha) hR (fun _ ↦ hScale) hζ).2
  simpa only [hEq] using h

end NHBandPoisson
