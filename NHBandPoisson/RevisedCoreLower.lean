module

public import NHBandPoisson.RevisedCoreCofactor

/-! A lower bound for the mean response of the two-end completion.
We work in a common eigenbasis of the endpoint Gram matrices. In place
of averaging random projections, resample one column, average independent
signs of the inverse rows, and mix the two sets of source columns. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W : ℕ} {I : Type*} [Fintype I]

def revisedCoreInverseLaw (μ : Measure (BandMatrix W 2)) := μ.map (fun M ↦ M⁻¹)

theorem revisedCore_inverse_row_spread (hW : 0 < W) (μ : Measure (BandMatrix W 2))
    [IsProbabilityMeasure μ] (h : RevisedCoreColumnMoment W μ)
    (hdet : ∀ᵐ M ∂μ, M.det ≠ 0)
    (hU : RevisedCoreEndRotations (revisedCoreInverseLaw μ)) (j : Site W 2) :
    ENNReal.ofReal ((W:ℝ)/16) ≤
      ∑ i, ∫⁻ Y, ENNReal.ofReal ‖Y j i‖ ∂revisedCoreInverseLaw μ := by
  have hm : Measurable (fun M : BandMatrix W 2 ↦
      ENNReal.ofReal (Real.sqrt (∑ i, ‖M j i‖^2))) :=
    (Finset.measurable_fun_sum _ (fun i _ ↦
      (measurable_id.eval_matrix (i:=j) (j:=i)).norm.pow_const 2)).sqrt.ennreal_ofReal
  have hrow := revisedCore_row_spread hW (revisedCoreInverseLaw μ) hU j
  unfold revisedCoreInverseLaw at hrow
  rw [lintegral_map hm measurable_complexMatrixInverse] at hrow
  have hl := revisedCore_inverse_row_lower hW μ h hdet j
  have he : ENNReal.ofReal (Real.sqrt W) * ENNReal.ofReal (Real.sqrt W / 2) =
      ENNReal.ofReal 8 * ENNReal.ofReal ((W:ℝ)/16) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (by norm_num),
      ← mul_div_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
    congr 1
    ring
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal 8 ≠ 0)
    ENNReal.ofReal_ne_top).mp
  rw [← he]
  exact (mul_le_mul_of_nonneg_left hl zero_le).trans hrow

/-- At least one of the two sets of W sources sees the full
Hilbert–Schmidt size of the evaluation operator, on average. -/
theorem revisedCore_completion_lower (hW : 0 < W) (μ : Measure (BandMatrix W 2))
    [IsProbabilityMeasure μ] (h : RevisedCoreColumnMoment W μ)
    (hdet : ∀ᵐ M ∂μ, M.det ≠ 0)
    (hU : RevisedCoreEndRotations (revisedCoreInverseLaw μ))
    (hS : RevisedCoreRowSigns (revisedCoreInverseLaw μ))
    (P : Matrix I (Site W 2) ℂ) :
    ENNReal.ofReal (Real.sqrt (matrixSquareMass P)) * ENNReal.ofReal ((W:ℝ)/16) ≤
      ENNReal.ofReal 8 * ∑ i, ∫⁻ M, ENNReal.ofReal ‖revisedCoreImage P i M⁻¹‖ ∂μ := by
  have hl := revisedCoreImage_sum_lower (revisedCoreInverseLaw μ) hS P
    (revisedCore_inverse_row_spread hW μ h hdet hU)
  refine hl.trans_eq ?_
  apply congrArg (ENNReal.ofReal 8 * ·)
  exact Finset.sum_congr rfl fun i _ ↦ lintegral_map
    (continuous_revisedCoreImage P i).measurable.norm.ennreal_ofReal measurable_complexMatrixInverse

end NHBandPoisson
