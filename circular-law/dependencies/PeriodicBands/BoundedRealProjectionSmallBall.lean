module

public import PeriodicBands.QuadraticLowerTail
public import PeriodicBands.BoundedLinearLowerTail
public import PeriodicBands.RealMatrixContraction

/-! # The bounded centered real-matrix projection small-ball estimate

This is the bounded-input step of (C.15), uniform in the deterministic shift.
The original unbounded entry-law selector reduction is a separate step.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def realProjectionFailureRate (M v : ℝ) : ℝ :=
  min (quadraticLowerTailParameter M v * v / 4) (v / (16 * (M ^ 2 + 1)))

theorem realProjectionFailureRate_pos (M : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < realProjectionFailureRate M v := by
  have hq := quadraticLowerTailParameter_pos M hv
  apply lt_min <;> positivity

theorem bounded_real_projection_affine_smallBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    {v : ℝ} (hv : 0 < v) (hVariance : ∀ i, v ≤ ∫ y, y ^ 2 ∂μ i)
    (A : Matrix ι ι ℝ) (hCap : (1 - A.transpose * A).PosSemidef) (b : ι → ℝ) :
    (Measure.pi μ).real {x : ι → ℝ |
      (∑ i, ((A *ᵥ x) i + b i) ^ 2) ≤ (v / 4) * (A.transpose * A).trace} ≤
      2 * Real.exp (-realProjectionFailureRate M v * (A.transpose * A).trace) := by
  let H := A.transpose * A
  let r := H.trace
  let u := ∑ i, b i ^ 2
  let E : Set (ι → ℝ) := {x | (∑ i, (A *ᵥ x) i ^ 2) ≤ (v / 2) * r}
  let L : Set (ι → ℝ) := {x | (∑ i, (A.transpose *ᵥ b) i * x i) ≤ -(u + (v / 4) * r) / 2}
  have hPSD : H.PosSemidef := by simpa [H] using Matrix.posSemidef_conjTranspose_mul_self A
  have hTrace : 0 ≤ r := hPSD.trace_nonneg
  have hEnergy : (Measure.pi μ).real E ≤ Real.exp (-(quadraticLowerTailParameter M v * v / 4) * r) := by
    simpa only [E, H, real_matrix_image_energy] using
      bounded_quadratic_energy_lower_tail μ hM hBound hMean hv hVariance H hPSD hCap
  have hLinear : (Measure.pi μ).real L ≤ Real.exp (-((v / 4) * r) / (4 * (M ^ 2 + 1))) :=
    bounded_linear_affine_cancellation_tail μ hM hBound hMean (A.transpose *ᵥ b)
      (real_transpose_image_energy_le A hCap b) ((v / 4) * r)
  have hSub : {x : ι → ℝ | (∑ i, ((A *ᵥ x) i + b i) ^ 2) ≤ (v / 4) * r} ⊆ E ∪ L := by
    intro x hx
    by_cases hE : x ∈ E
    · exact Or.inl hE
    · right
      change (∑ i, (A.transpose *ᵥ b) i * x i) ≤ _
      change ¬ (∑ i, (A *ᵥ x) i ^ 2) ≤ (v / 2) * r at hE
      change (∑ i, ((A *ᵥ x) i + b i) ^ 2) ≤ _ at hx
      rw [real_affine_image_energy] at hx
      dsimp only [u]
      linarith [lt_of_not_ge hE]
  have hRate1 : realProjectionFailureRate M v ≤ quadraticLowerTailParameter M v * v / 4 := min_le_left _ _
  have hRate2 : realProjectionFailureRate M v ≤ v / (16 * (M ^ 2 + 1)) := min_le_right _ _
  have hEnergy' : (Measure.pi μ).real E ≤ Real.exp (-realProjectionFailureRate M v * r) := by
    apply hEnergy.trans
    apply Real.exp_le_exp.mpr
    have hScale := mul_le_mul_of_nonneg_right hRate1 hTrace
    linarith
  have hLinear' : (Measure.pi μ).real L ≤ Real.exp (-realProjectionFailureRate M v * r) := by
    apply hLinear.trans
    apply Real.exp_le_exp.mpr
    have hScale := mul_le_mul_of_nonneg_right hRate2 hTrace
    have hIdentity : -((v / 4) * r) / (4 * (M ^ 2 + 1)) = -(v / (16 * (M ^ 2 + 1))) * r := by field_simp <;> ring
    rw [hIdentity]
    linarith
  calc
    _ ≤ (Measure.pi μ).real (E ∪ L) := measureReal_mono (h₂ := measure_ne_top _ _) hSub
    _ ≤ (Measure.pi μ).real E + (Measure.pi μ).real L := measureReal_union_le E L
    _ ≤ _ := by linarith

end PeriodicBands
