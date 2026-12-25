module

public import NHBandPoisson.SchurFlagGaussianRows
public import NHBandPoisson.SchurFlagRowEnergy

/-! The product of the row-action densities in one block of the
ordered Schur flag formula. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix NNReal ENNReal ComplexOrder

namespace NHBandPoisson

variable {R I K J : Type*} [Fintype R] [Fintype I] [Fintype K] [Fintype J]
  [DecidableEq R] [DecidableEq K]

private theorem posDet_re_of_flagCovariance_posDef {C : Matrix K K ℂ}
    (hC : C.PosDef) : 0 < C.det.re := by
  have h : 0 ≤ C.det := hC.posSemidef.det_nonneg
  have hn : C.det ≠ 0 := (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit))
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h
  exact lt_of_le_of_ne hr (fun hz ↦ hn (Complex.ext hz.symm hi.symm))

/-- The Gaussian prefactor for one row block, in the notation of the
compressed block projections and covariance of the flag. -/
theorem prod_gaussianConstraintRowDensity_eq_trace
    {σ : ℝ≥0} (hσ : 0 < σ) (e : I ↪ R) (f : J ↪ R)
    (V : Matrix R K ℂ) (A : Matrix K K ℂ)
    (hC : (flagConstraintCovariance ((flagActiveRows e)ᴴ * flagActiveRows e) V).PosDef) :
    let C := flagRestrictedRowAction e V
    let Y := flagActiveRows f * V * A
    let Cov := flagConstraintCovariance ((flagActiveRows e)ᴴ * flagActiveRows e) V
    let T := flagConstraintCovariance ((flagActiveRows f)ᴴ * flagActiveRows f) V
    (∏ r : J, gaussianConstraintRowDensity σ C (Y r)) =
      ENNReal.ofReal ((2 * Real.pi * (σ : ℝ))⁻¹ ^ (Fintype.card K * Fintype.card J) *
        Real.exp (-(Aᴴ * T * A * Cov⁻¹).trace.re / (2 * (σ : ℝ))) /
          Cov.det.re ^ Fintype.card J) := by
  intro C Y Cov T
  let q (r : J) := (star (Y r) ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ Y r)).re
  let c : ℝ := (2 * Real.pi * (σ : ℝ))⁻¹
  let v : ℝ := 2 * (σ : ℝ)
  let d : ℝ := Cov.det.re
  have hd : 0 < d := posDet_re_of_flagCovariance_posDef hC
  have hc : 0 < c := by
    have hσ' : (0 : ℝ) < (σ : ℝ) := hσ
    unfold c
    positivity
  have hDet : (C * Cᴴ).det.re = d := by
    change (C * Cᴴ).det.re = Cov.det.re
    rw [show C * Cᴴ = Covᵀ from flagRestrictedRowAction_gram e V,Matrix.det_transpose]
  have hTrace : (∑ r, q r) = (Aᴴ * T * A * Cov⁻¹).trace.re :=
    sum_schurFlagRowEnergy_eq_trace e f V A
  have hx (r : J) : gaussianConstraintRowDensity σ C (Y r) =
      ENNReal.ofReal (c ^ Fintype.card K * Real.exp (-q r / v) / d) := by
    unfold gaussianConstraintRowDensity
    rw [hDet]
  simp_rw [hx]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),Finset.prod_div_distrib,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,Finset.card_univ,← pow_mul,
    ← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib,hTrace]

end NHBandPoisson
