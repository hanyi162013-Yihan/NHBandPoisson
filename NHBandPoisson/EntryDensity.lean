module

public import NHBandPoisson.Model
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The planar density of a single matrix entry. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

/-- A circular complex Gaussian of real and imaginary component variance σ. -/
noncomputable def circularGaussian (σ : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 σ).prod (gaussianReal 0 σ)).map Complex.equivRealProdCLM.symm

instance (σ : ℝ≥0) : IsProbabilityMeasure (circularGaussian σ) := by
  unfold circularGaussian
  infer_instance

theorem entryLaw_eq_circularGaussian (W : ℕ) :
    entryLaw W = circularGaussian ((6 * (W : ℝ≥0))⁻¹) := rfl

noncomputable def circularGaussianDensity (σ : ℝ≥0) (z : ℂ) : ℝ≥0∞ :=
  gaussianPDF 0 σ z.re * gaussianPDF 0 σ z.im

theorem measurable_circularGaussianDensity (σ : ℝ≥0) : Measurable (circularGaussianDensity σ) :=
  ((measurable_gaussianPDF 0 _).comp Complex.continuous_re.measurable).mul
    ((measurable_gaussianPDF 0 _).comp Complex.continuous_im.measurable)

theorem circularGaussian_eq_withDensity {σ : ℝ≥0} (hσ : σ ≠ 0) :
    circularGaussian σ = volume.withDensity (circularGaussianDensity σ) := by
  let e := Complex.measurableEquivRealProd.symm
  have hmeas : Measurable (gaussianPDF 0 σ) := measurable_gaussianPDF 0 σ
  change (((gaussianReal 0 σ).prod (gaussianReal 0 σ)).map e) = _
  rw [gaussianReal_of_var_ne_zero _ hσ, prod_withDensity hmeas hmeas]
  ext S hS
  rw [e.map_apply, withDensity_apply _ (e.measurable hS), withDensity_apply _ hS]
  have hcomp (p : ℝ × ℝ) :
      gaussianPDF 0 σ p.1 * gaussianPDF 0 σ p.2 = circularGaussianDensity σ (e p) := rfl
  simp_rw [hcomp]
  rw [← setLIntegral_map hS (measurable_circularGaussianDensity σ) e.measurable]
  change (∫⁻ z in S, circularGaussianDensity σ z ∂(volume : Measure (ℝ × ℝ)).map e) = _
  rw [Complex.volume_preserving_equiv_real_prod.symm.map_eq]

theorem circularGaussianDensity_eq_radial {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    circularGaussianDensity σ z =
      ENNReal.ofReal ((2 * Real.pi * (σ : ℝ))⁻¹ *
        Real.exp (-‖z‖ ^ 2 / (2 * (σ : ℝ)))) := by
  have hA : 0 < 2 * Real.pi * (σ : ℝ) := by positivity
  unfold circularGaussianDensity
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero]
  calc
    _ = ((Real.sqrt (2 * Real.pi * (σ : ℝ)))⁻¹ *
        (Real.sqrt (2 * Real.pi * (σ : ℝ)))⁻¹) *
        (Real.exp (-z.re ^ 2 / (2 * (σ : ℝ))) *
          Real.exp (-z.im ^ 2 / (2 * (σ : ℝ)))) := by ring
    _ = _ := by
      rw [← mul_inv, Real.mul_self_sqrt hA.le, ← Real.exp_add,
        Complex.sq_norm, Complex.normSq_apply]
      congr 2
      ring

/-- The real-valued radial density of a centered circular Gaussian. -/
noncomputable def circularGaussianDensityReal (σ : ℝ≥0) (z : ℂ) : ℝ :=
  (2 * Real.pi * (σ : ℝ))⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * (σ : ℝ)))

theorem circularGaussianDensity_eq_ofReal {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    circularGaussianDensity σ z = ENNReal.ofReal (circularGaussianDensityReal σ z) :=
  circularGaussianDensity_eq_radial hσ z

theorem continuous_circularGaussianDensityReal (σ : ℝ≥0) :
    Continuous (circularGaussianDensityReal σ) := by
  unfold circularGaussianDensityReal
  fun_prop

theorem circularGaussianDensityReal_nonneg (σ : ℝ≥0) (z : ℂ) :
    0 ≤ circularGaussianDensityReal σ z := by
  unfold circularGaussianDensityReal
  positivity

theorem circularGaussianDensityReal_le_at_zero (σ : ℝ≥0) (z : ℂ) :
    circularGaussianDensityReal σ z ≤ circularGaussianDensityReal σ 0 := by
  have h : -‖z‖ ^ 2 / (2 * (σ : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have he := Real.exp_le_exp.mpr h
  unfold circularGaussianDensityReal
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div]
  exact mul_le_mul_of_nonneg_left he (by positivity)

noncomputable def entryDensity (W : ℕ) (z : ℂ) : ℝ≥0∞ :=
  circularGaussianDensity ((6 * (W : ℝ≥0))⁻¹) z

theorem measurable_entryDensity (W : ℕ) : Measurable (entryDensity W) :=
  measurable_circularGaussianDensity _

theorem entryLaw_eq_withDensity {W : ℕ} (hW : 0 < W) :
    entryLaw W = volume.withDensity (entryDensity W) := by
  rw [entryLaw_eq_circularGaussian]
  exact circularGaussian_eq_withDensity (by positivity)

/-- Centered circular Gaussian density, with mean-square modulus 1 / (3W). -/
theorem entryDensity_eq_radial {W : ℕ} (hW : 0 < W) (z : ℂ) :
    entryDensity W z =
      ENNReal.ofReal (3 * (W : ℝ) / Real.pi * Real.exp (-(3 * (W : ℝ)) * ‖z‖ ^ 2)) := by
  unfold entryDensity
  rw [circularGaussianDensity_eq_radial (by positivity), NNReal.coe_inv, NNReal.coe_mul]
  simp only [NNReal.coe_ofNat, NNReal.coe_natCast]
  have hw : (W : ℝ) ≠ 0 := by positivity
  have hp := Real.pi_ne_zero
  congr 2
  · field_simp
    ring
  · congr 1
    field_simp
    ring

end NHBandPoisson
