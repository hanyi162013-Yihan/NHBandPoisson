module

public import NHBandPoisson.CircularGaussianMoments

/-! Distinct Gaussian rows produce atomless real and imaginary parts
of off-diagonal complex projector entries. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace NHBandPoisson

theorem circularGaussian_map_mul_const (σ : ℝ≥0) (c : ℂ) :
    (circularGaussian σ).map (fun z ↦ z * c) = circularGaussian (σ * ‖c‖₊ ^ 2) := by
  let μ := Measure.pi (fun _ : Unit ↦ circularGaussian σ)
  have hm := (measurePreserving_eval (μ := fun _ : Unit ↦ circularGaussian σ) ()).map_eq
  have hMap : (μ.map (fun x ↦ x ())).map (fun z ↦ z * c) =
      μ.map (fun x ↦ x () * c) := Measure.map_map
    (continuous_id.mul continuous_const).measurable (measurable_pi_apply ())
  rw [← hm, hMap]
  simpa [μ, mul_comm c] using
    circularGaussian_weighted_sum (fun _ : Unit ↦ σ) (fun _ : Unit ↦ c)

def complexPart (imag : Bool) (z : ℂ) : ℝ := if imag then z.im else z.re

theorem continuous_complexPart (imag : Bool) : Continuous (complexPart imag) := by
  cases imag
  · exact Complex.continuous_re
  · exact Complex.continuous_im

theorem circularGaussian_map_complexPart (σ : ℝ≥0) (imag : Bool) :
    (circularGaussian σ).map (complexPart imag) = gaussianReal 0 σ := by
  cases imag
  · exact circularGaussian_map_re σ
  · exact circularGaussian_map_im σ

theorem ae_circularGaussian_mul_const_complexPart_ne {σ : ℝ≥0} (hσ : σ ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (imag : Bool) (t : ℝ) :
    ∀ᵐ z ∂circularGaussian σ, complexPart imag (z * c) ≠ t := by
  let F (z : ℂ) := complexPart imag (z * c)
  have hMul : Measurable (fun z : ℂ ↦ z * c) :=
    (continuous_id.mul continuous_const).measurable
  have hF : Measurable F := (continuous_complexPart imag).measurable.comp hMul
  have hMap : (circularGaussian σ).map F = gaussianReal 0 (σ * ‖c‖₊ ^ 2) := by
    change (circularGaussian σ).map (complexPart imag ∘ (· * c)) = _
    rw [← Measure.map_map (continuous_complexPart imag).measurable hMul,
      circularGaussian_map_mul_const, circularGaussian_map_complexPart]
  have hVar : σ * ‖c‖₊ ^ 2 ≠ 0 := mul_ne_zero hσ (pow_ne_zero _ (nnnorm_ne_zero_iff.mpr hc))
  have hVol : ∀ᵐ x : ℝ ∂volume, x ≠ t := by rw [ae_iff]; simp
  have h : ∀ᵐ x ∂(circularGaussian σ).map F, x ≠ t := by
    rw [hMap]
    exact (gaussianReal_absolutelyContinuous 0 hVar).ae_le hVol
  exact ae_of_ae_map hF.aemeasurable h

theorem ae_circularGaussian_prod_mul_conj_complexPart_ne {σ τ : ℝ≥0} (hσ : σ ≠ 0)
    (hτ : τ ≠ 0) (imag : Bool) (t : ℝ) :
    ∀ᵐ p ∂(circularGaussian τ).prod (circularGaussian σ), complexPart imag (p.2 * conj p.1) ≠ t := by
  have hF : Continuous (fun p : ℂ × ℂ ↦ complexPart imag (p.2 * conj p.1)) :=
    (continuous_complexPart imag).comp (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst))
  have hSet : MeasurableSet {p : ℂ × ℂ | complexPart imag (p.2 * conj p.1) ≠ t} :=
    (hF.measurable (measurableSet_singleton t)).compl
  apply (Measure.ae_prod_iff_ae_ae hSet).mpr
  have hVol : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have hNZ : ∀ᵐ z ∂circularGaussian τ, z ≠ 0 := by
    rw [circularGaussian_eq_withDensity hτ]
    exact (withDensity_absolutelyContinuous _ _).ae_le hVol
  filter_upwards [hNZ] with w hw
  exact ae_circularGaussian_mul_const_complexPart_ne hσ (by simpa using hw) imag t

end NHBandPoisson
