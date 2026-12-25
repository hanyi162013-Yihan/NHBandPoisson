module

public import NHBandPoisson.UnfoldedRingMean
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Change of variables turns the density approximation on the support
of a test into an error estimate for its unfolded first moment. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

theorem abs_integral_unfoldedRingTest_sub_le_of_density {W ℓ : ℕ} (hW : 0<W) (hℓ : 0<ℓ)
    {s ν η : ℝ} (hs : 0<s) (hν : 0<ν) (hη : 0≤η)
    (hScale : s^2=(((W*ℓ:ℕ):ℝ))*ν) (z : ℂ)
    {f : ℂ → ℝ} (hf : Continuous f) (hC : HasCompactSupport f)
    (hf₀ : ∀ w, 0≤f w) (hf₁ : ∀ w, f w≤1)
    (hApprox : ∀ u, f u≠0 →
      |(finiteRingDensity W ℓ (z+u/(s:ℂ))).toReal-ν|≤η) :
    |(∫ A : BandMatrix W ℓ, ∑ j, f ((s:ℂ)*(orderedEigenvalues A j-z)) ∂matrixLaw W ℓ) -
      (∫ u : ℂ, f u)|≤(η/ν)*(∫ u : ℂ, f u) := by
  let N : ℝ := ((W*ℓ:ℕ):ℝ)
  let d (u : ℂ) := (finiteRingDensity W ℓ (z+u/(s:ℂ))).toReal
  let g (u : ℂ) := ν⁻¹*(f u*d u)
  have hN : 0<N := by unfold N; exact_mod_cast Nat.mul_pos hW hℓ
  have hs' : N/s^2=ν⁻¹ := by
    change s^2=N*ν at hScale
    rw [hScale]
    field_simp
  have hd : Continuous d :=
    (continuous_finiteRingDensity_toReal hW hℓ).comp
      (continuous_const.add (continuous_id.div_const _))
  have hG : Integrable g (volume : Measure ℂ) := by
    have hcont : Continuous (fun u ↦ f u*d u) := hf.mul hd
    have hSupp : HasCompactSupport (fun u ↦ f u*d u) := hC.mul_right
    exact (hcont.integrable_of_hasCompactSupport hSupp).const_mul _
  have hF : Integrable f (volume : Measure ℂ) := hf.integrable_of_hasCompactSupport hC
  have hId := integral_unfoldedRingTest_eq_meanDensity hW hℓ hs z hf.measurable hf₀ hf₁
  change _ = (N/s^2)*(∫ u, f u*d u) at hId
  rw [hId, hs', ← integral_const_mul]
  change |(∫ u, g u)-(∫ u, f u)| ≤ _
  rw [← integral_sub hG hF, ← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hF.const_mul (η/ν))
  refine Filter.Eventually.of_forall fun u ↦ ?_
  change ‖g u-f u‖ ≤ (η/ν)*f u
  have hE : g u-f u = (f u/ν)*(d u-ν) := by unfold g; field_simp
  rw [hE,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hf₀ _) hν.le)]
  by_cases hu : f u = 0
  · simp [hu]
  · calc
      _ ≤ (f u/ν)*η := mul_le_mul_of_nonneg_left (hApprox u hu) (div_nonneg (hf₀ _) hν.le)
      _ = _ := by ring

end NHBandPoisson
