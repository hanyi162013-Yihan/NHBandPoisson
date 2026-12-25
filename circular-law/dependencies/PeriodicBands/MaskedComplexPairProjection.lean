module

public import PeriodicBands.MaskedComplexPairGeometry
public import PeriodicBands.BoundedComplexProjectionSmallBall

/-! # Conditional complex-pair projection concentration under the exact fair-bit law -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem masked_complex_pair_projection_small_ball {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1)
    (σ : ι → Bool) (x y : ι → ℂ) (b : κ → ℂ)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hLower : ∀ j, σ j = true → δ ≤ ‖x j - y j‖)
    (hUpper : ∀ j, σ j = true → ‖x j - y j‖ ≤ M) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ε : ι → Bool | (∑ i, ‖(T *ᵥ maskedPairValue σ x y ε) i + b i‖ ^ 2) ≤
        (δ ^ 2 / 16) * ∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2} ≤
      2 * Real.exp (-(realProjectionFailureRate 1 1 * (δ / (2 * M)) ^ 2) *
        ∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2) := by
  let A := T * Matrix.diagonal (maskedPairCoefficient σ x y M)
  let b' : κ → ℂ := fun i => ((T *ᵥ maskedPairCenter σ x y) i + b i) / (M : ℂ)
  let S := ∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2
  let S' := ∑ i, ∑ j, ‖A i j‖ ^ 2
  have hA : ‖A‖ ≤ 1 := masked_pair_weighted_matrix_norm T hT σ x y hM hUpper
  have hMass : (δ / (2 * M)) ^ 2 * S ≤ S' := masked_pair_weighted_energy_lower T σ x y hδ hM hLower
  have hMean : ∫ z : ℝ, z ∂rademacherLaw = 0 := rademacherEntryLaw.centered
  have hVar : (1 : ℝ) ≤ ∫ z : ℝ, z ^ 2 ∂rademacherLaw := rademacherEntryLaw.variance.ge
  have hSmall := bounded_complex_projection_affine_smallBall (fun _ : ι => rademacherLaw)
    (by norm_num : (0 : ℝ) ≤ 1) (fun _ => rademacher_law_abs_le_one) (fun _ => hMean)
    (by norm_num : (0 : ℝ) < 1) (fun _ => hVar) A hA b'
  let E : Set (ι → ℝ) := {z | (∑ i, ‖(A *ᵥ (fun j => (z j : ℂ))) i + b' i‖ ^ 2) ≤ (1 / 4 : ℝ) * S'}
  have hE : MeasurableSet E := by
    apply measurableSet_le
    · simp only [Matrix.mulVec, dotProduct]
      fun_prop
    · fun_prop
  have hEq := congrArg ENNReal.toReal ((fair_sign_vector_measurePreserving (ι := ι)).measure_preimage hE.nullMeasurableSet)
  change (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
    ((fun ε : ι → Bool => fun j => fairBitSign (ε j)) ⁻¹' E) = (Measure.pi (fun _ : ι => rademacherLaw)).real E at hEq
  have hBudget : (δ ^ 2 / 16) * S ≤ M ^ 2 * ((1 / 4 : ℝ) * S') := by
    calc
      _ = (M ^ 2 / 4) * ((δ / (2 * M)) ^ 2 * S) := by field_simp; ring
      _ ≤ (M ^ 2 / 4) * S' := mul_le_mul_of_nonneg_left hMass (by positivity)
      _ = _ := by ring
  have hEnergy (ε : ι → Bool) : (∑ i, ‖(T *ᵥ maskedPairValue σ x y ε) i + b i‖ ^ 2) =
      M ^ 2 * (∑ i, ‖(A *ᵥ (fun j => (fairBitSign (ε j) : ℂ))) i + b' i‖ ^ 2) := by
    simp_rw [masked_pair_image_affine T σ x y ε b hM.ne', norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    rw [Finset.mul_sum]
  have hSub : {ε : ι → Bool | (∑ i, ‖(T *ᵥ maskedPairValue σ x y ε) i + b i‖ ^ 2) ≤ (δ ^ 2 / 16) * S} ⊆
      ((fun ε : ι → Bool => fun j => fairBitSign (ε j)) ⁻¹' E) := by
    intro ε hε
    have hBound : M ^ 2 * (∑ i, ‖(A *ᵥ (fun j => (fairBitSign (ε j) : ℂ))) i + b' i‖ ^ 2) ≤
        M ^ 2 * ((1 / 4 : ℝ) * S') := by
      rw [← hEnergy ε]
      exact hε.trans hBudget
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hM)).mp hBound
  have hProb := (measureReal_mono (μ := EllipticLaw.subsetSamplingMeasure fairChoiceParameter)
    (h₂ := measure_ne_top _ _) hSub).trans (hEq.le.trans hSmall)
  have hRate : 0 ≤ realProjectionFailureRate 1 1 := (realProjectionFailureRate_pos 1 (by norm_num : (0 : ℝ) < 1)).le
  apply hProb.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hMass hRate
  nlinarith

end PeriodicBands
