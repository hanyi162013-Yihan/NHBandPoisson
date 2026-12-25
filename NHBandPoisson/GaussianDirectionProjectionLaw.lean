module

public import NHBandPoisson.KernelSphereLaw

/-! A projection of independent circular Gaussian coordinates has the
law of one circular Gaussian scaled by the length of the direction. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate Matrix NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem map_circularGaussian_pi_directionProjection (σ : ℝ≥0) (v : I → ℂ) :
    (Measure.pi (fun _ : I ↦ circularGaussian σ)).map (fun x ↦ ∑ j, conj (v j) * x j) =
      (circularGaussian σ).map (fun z ↦ (Real.sqrt (directionLengthSq v) : ℂ) * z) := by
  let μ := Measure.pi (fun _ : I ↦ circularGaussian σ)
  by_cases hv : v = 0
  · subst v
    simp [directionLengthSq, Measure.map_const]
  obtain ⟨i⟩ := ‹Nonempty I›
  let a := normalizedGaussianDirection v
  let c := Real.sqrt (directionLengthSq v)
  have ha : directionLengthSq a = 1 := directionLengthSq_normalizedGaussianDirection hv
  have hc : c ≠ 0 := (Real.sqrt_pos_of_pos (lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm (mt (directionLengthSq_eq_zero_iff v).mp hv)))).ne'
  obtain ⟨U, hU, _, hRow⟩ := exists_unitary_row i a ha
  let R (x : I → ℂ) := U *ᵥ x
  let S (z : ℂ) := (c : ℂ) * z
  have hR : Measurable R := (continuous_const.matrix_mulVec continuous_id).measurable
  have hS : Measurable S := (continuous_const.mul continuous_id).measurable
  have hEval : Measurable (fun z : I → ℂ ↦ z i) := measurable_pi_apply i
  have hEq (x : I → ℂ) : (∑ j, conj (v j) * x j) = S (R x i) := by
    change _ = (c : ℂ) * ∑ j, U i j * x j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hRow]
    change conj (v j) * x j = (c : ℂ) * (conj ((↑c⁻¹ : ℂ) * v j) * x j)
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_inv, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc), one_mul]
  change μ.map (fun x ↦ ∑ j, conj (v j) * x j) = _
  rw [show (fun x : I → ℂ ↦ ∑ j, conj (v j) * x j) = (S ∘ (fun z : I → ℂ ↦ z i)) ∘ R from funext hEq,
    ← Measure.map_map (hS.comp hEval) hR, show μ.map R = μ from map_circularGaussian_pi_mulVec σ U hU,
    ← Measure.map_map hS hEval, (measurePreserving_eval (fun _ : I ↦ circularGaussian σ) i).map_eq]

end NHBandPoisson
