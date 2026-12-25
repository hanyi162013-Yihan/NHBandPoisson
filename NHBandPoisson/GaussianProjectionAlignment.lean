module

public import NHBandPoisson.ComplexUnitaryHaar

/-! A linear projection can be realized by a single coordinate
after a unitary change of basis that preserves the total squared norm. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem exists_unitary_directionProjection_eq_scaled_eval (v : I → ℂ) (i : I) :
    ∃ U : ComplexUnitary I, ∀ x : I → ℂ,
      (∑ j, conj (v j) * x j) = (Real.sqrt (directionLengthSq v) : ℂ) * (U.val *ᵥ x) i := by
  by_cases hv : v = 0
  · subst v
    exact ⟨1, fun x ↦ by simp [directionLengthSq]⟩
  let a := normalizedGaussianDirection v
  let c := Real.sqrt (directionLengthSq v)
  have ha : directionLengthSq a = 1 := directionLengthSq_normalizedGaussianDirection hv
  have hc : c ≠ 0 := (Real.sqrt_pos_of_pos (lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm (mt (directionLengthSq_eq_zero_iff v).mp hv)))).ne'
  obtain ⟨U, hU, hU', hRow⟩ := exists_unitary_row i a ha
  refine ⟨⟨U, hU', hU⟩, fun x ↦ ?_⟩
  change _ = (c : ℂ) * ∑ j, U i j * x j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hRow]
  change conj (v j) * x j = (c : ℂ) * (conj ((↑c⁻¹ : ℂ) * v j) * x j)
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc), one_mul]

theorem exists_unit_phase_for_norm (c : ℂ) :
    ∃ e : ℂ, ‖e‖₊ = 1 ∧ (‖c‖ : ℂ) * e = c := by
  by_cases hc : c = 0
  · exact ⟨1, by simp [hc]⟩
  let e := c / (‖c‖ : ℂ)
  have hNorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have he : ‖e‖ = 1 := by
    change ‖c / (‖c‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c), div_self hNorm]
  refine ⟨e, Subtype.ext he, ?_⟩
  change (‖c‖ : ℂ) * (c / (‖c‖ : ℂ)) = c
  field_simp [Complex.ofReal_ne_zero.mpr hNorm]

end NHBandPoisson
