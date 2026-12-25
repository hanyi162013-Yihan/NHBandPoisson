module

public import PeriodicBands.BoundedAffineQuadraticSmallBall
public import PeriodicBands.ComplexProjectionGeometry

/-! # Bounded-input complex projection small balls with arbitrary shifts

The complex matrix can be rectangular. The tested coordinates are real,
independent, centered and bounded, with a uniform second-moment floor.
The original entry-law selector reduction is not assumed here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem bounded_complex_projection_affine_smallBall {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    {v : ℝ} (hv : 0 < v) (hVariance : ∀ i, v ≤ ∫ y, y ^ 2 ∂μ i)
    (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (b : κ → ℂ) :
    (Measure.pi μ).real {x : ι → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
      (v / 4) * ∑ i, ∑ j, ‖T i j‖ ^ 2} ≤
      2 * Real.exp (-realProjectionFailureRate M v * ∑ i, ∑ j, ‖T i j‖ ^ 2) := by
  have h := bounded_affine_quadratic_smallBall μ hM hBound hMean hv hVariance
    (complexRealGram T) (complexRealGram_posSemidef T) (complexRealGram_cap_of_norm_le_one T hT)
    (complexProjectionShiftCoefficient T b) (∑ i, ‖b i‖ ^ 2)
    (complex_projection_shift_coefficient_budget T hT b)
  simpa only [← complex_real_affine_energy_identity, complexRealGram_trace] using h

theorem bounded_complex_projection_rank_scale {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    {v : ℝ} (hv : 0 < v) (hVariance : ∀ i, v ≤ ∫ y, y ^ 2 ∂μ i)
    (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (b : κ → ℂ)
    {ell r : ℝ} (hell : 0 < ell) (hMass : ell * r ≤ ∑ i, ∑ j, ‖T i j‖ ^ 2) :
    (Measure.pi μ).real {x : ι → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
      (v * ell / 4) * r} ≤
      2 * Real.exp (-(realProjectionFailureRate M v * ell) * r) := by
  have hSub : {x : ι → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤ (v * ell / 4) * r} ⊆
      {x : ι → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
        (v / 4) * ∑ i, ∑ j, ‖T i j‖ ^ 2} := by
    intro x hx
    have hScale := mul_le_mul_of_nonneg_left hMass (show 0 ≤ v / 4 by positivity)
    change _ ≤ _ at hx ⊢
    nlinarith
  apply ((measureReal_mono (μ := Measure.pi μ) (h₂ := measure_ne_top _ _) hSub).trans
    (bounded_complex_projection_affine_smallBall μ hM hBound hMean hv hVariance T hT b)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hRate := (realProjectionFailureRate_pos M hv).le
  have hScale := mul_le_mul_of_nonneg_left hMass hRate
  nlinarith

end PeriodicBands
