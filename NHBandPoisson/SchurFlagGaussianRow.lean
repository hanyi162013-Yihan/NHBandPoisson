module

public import NHBandPoisson.SchurFlagGaussianProjection
public import NHBandPoisson.ComplexKernelGaussianShift

/-! Exact constrained Gaussian integration for a row of the flag coarea
formula. The determinant of the chosen pivot cancels the graph volume. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix BigOperators NNReal ENNReal ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A particular solution with all free coordinates zero. -/
def gaussianConstraintPivotShift (S : Matrix I I ℂ) (s : I → ℂ) : I ⊕ J → ℂ :=
  Sum.elim (S⁻¹ *ᵥ s) 0

omit [DecidableEq J] in
theorem constraintPivotMatrix_mulVec_pivotShift
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (hS : S.det ≠ 0) (s : I → ℂ) :
    constraintPivotMatrix S (S * B) *ᵥ gaussianConstraintPivotShift S s = s := by
  have h : constraintPivotMatrix S (S * B) = Matrix.fromCols S (S * B) := rfl
  rw [h,gaussianConstraintPivotShift,Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_zero,
    add_zero,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS),
    Matrix.one_mulVec]

/-- With the pivot determinant divided out, the Gaussian fibre weight is
the row covariance determinant times a Gaussian regression expectation. -/
theorem lintegral_gaussianConstraintRow {σ : ℝ≥0} (hσ : 0 < σ)
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (hS : S.det ≠ 0) (s : I → ℂ)
    {F : (I ⊕ J → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    let C := constraintPivotMatrix S (S * B)
    let G := constraintKernelGraph B
    let P := kernelCoordinateProjection G
    let a : I ⊕ J → ℂ := gaussianConstraintPivotShift S s
    let u := gaussianConstraintLift C s
    ENNReal.ofReal (C * Cᴴ).det.re *
      (∫⁻ y : J → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq (G *ᵥ y + a) / (2 * (σ : ℝ)))) *
        F (G *ᵥ y + a)) =
      ENNReal.ofReal (‖S.det‖ ^ 2) *
        (ENNReal.ofReal (Real.exp (-((star s ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ s)).re) / (2 * (σ : ℝ)))) *
          (ENNReal.ofReal ((2 * Real.pi * (σ : ℝ)) ^ Fintype.card J) *
            ∫⁻ x, F (P *ᵥ x + u) ∂Measure.pi (fun _ : I ⊕ J ↦ circularGaussian σ))) := by
  intro C G P a u
  have hCa : C *ᵥ a = s := constraintPivotMatrix_mulVec_pivotShift S B hS s
  have hPa : P *ᵥ a = a - u := by
    have h := kernelCoordinateProjection_constraintKernelGraph S B hS a
    dsimp only at h
    change P *ᵥ a = a - gaussianConstraintLift C (C *ᵥ a) at h
    rwa [hCa] at h
  have hU : a - P *ᵥ a = u := by rw [hPa,sub_sub_cancel]
  have hGram : (C * Cᴴ).det.re = ‖S.det‖ ^ 2 * (Gᴴ * G).det.re := by
    have h := congrArg Complex.re (det_constraintGram_eq_pivot_sq_mul_kernelGram S B)
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h
  have hC := det_constraintPivotMatrix_gram_ne_zero S B hS
  have hEnergy : directionLengthSq u = (star s ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ s)).re :=
    directionLengthSq_gaussianConstraintLift C hC s
  let g (x : I ⊕ J → ℂ) := F (x + a)
  have hg : Measurable g := hF.comp (measurable_id.add_const _)
  have hh := lintegral_complexKernelGaussian_shift hσ G
    (det_constraintKernelGraph_gram_ne_zero B) a hg
  dsimp only at hh
  change ENNReal.ofReal (Gᴴ * G).det.re *
      (∫⁻ y : J → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq (G *ᵥ y + a) / (2 * (σ : ℝ)))) *
        g (G *ᵥ y)) =
    ENNReal.ofReal (Real.exp (-directionLengthSq (a - P *ᵥ a) / (2 * (σ : ℝ)))) *
      (ENNReal.ofReal ((2 * Real.pi * (σ : ℝ)) ^ Fintype.card J) *
        ∫⁻ x, g (P *ᵥ (x - a)) ∂Measure.pi (fun _ : I ⊕ J ↦ circularGaussian σ)) at hh
  rw [hU,hEnergy] at hh
  have hArg (x : I ⊕ J → ℂ) : P *ᵥ (x - a) + a = P *ᵥ x + u := by
    rw [Matrix.mulVec_sub,← hU]
    abel
  simp only [g,hArg] at hh
  rw [hGram, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc, hh]

/-- Density of the full-rank Gaussian row constraint at the target value. -/
def gaussianConstraintRowDensity {K : Type*} [Fintype K]
    (σ : ℝ≥0) (C : Matrix I K ℂ) (s : I → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi * (σ : ℝ))⁻¹ ^ Fintype.card I) *
    Real.exp (-(star s ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ s)).re / (2 * (σ : ℝ))) /
      (C * Cᴴ).det.re)

private theorem constraintPivotMatrix_gram_det_re_pos
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (hS : S.det ≠ 0) :
    let C := constraintPivotMatrix S (S * B)
    0 < (C * Cᴴ).det.re := by
  intro C
  have h : 0 ≤ (C*Cᴴ).det := (Matrix.posSemidef_self_mul_conjTranspose C).det_nonneg
  have hn : (C*Cᴴ).det ≠ 0 := det_constraintPivotMatrix_gram_ne_zero S B hS
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h
  refine lt_of_le_of_ne hr (fun hz ↦ hn ?_)
  exact Complex.ext hz.symm hi.symm

/-- The Gaussian density on a Schur fibre equals the unconstrained
row-action density times expectation under its affine regression law. -/
theorem lintegral_gaussianConstraintRow_normalized {σ : ℝ≥0} (hσ : 0 < σ)
    (S : Matrix I I ℂ) (B : Matrix I J ℂ) (hS : S.det ≠ 0) (s : I → ℂ)
    {F : (I ⊕ J → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    let C := constraintPivotMatrix S (S * B)
    let G := constraintKernelGraph B
    let P := kernelCoordinateProjection G
    let a : I ⊕ J → ℂ := gaussianConstraintPivotShift S s
    let u := gaussianConstraintLift C s
    ENNReal.ofReal (((2 * Real.pi * (σ : ℝ))⁻¹ ^ Fintype.card (I ⊕ J)) / ‖S.det‖ ^ 2) *
      (∫⁻ y : J → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq (G *ᵥ y + a) / (2 * (σ : ℝ)))) *
        F (G *ᵥ y + a)) =
    gaussianConstraintRowDensity σ C s *
      ∫⁻ x, F (P *ᵥ x + u) ∂Measure.pi (fun _ : I ⊕ J ↦ circularGaussian σ) := by
  intro C G P a u
  let c : ℝ := 2 * Real.pi * (σ : ℝ)
  let d : ℝ := (C * Cᴴ).det.re
  let t : ℝ := ‖S.det‖ ^ 2
  let e : ℝ := Real.exp (-(star s ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ s)).re / (2 * (σ : ℝ)))
  let L := ∫⁻ y : J → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq (G *ᵥ y + a) / (2 * (σ : ℝ)))) *
    F (G *ᵥ y + a)
  let R := ∫⁻ x, F (P *ᵥ x + u) ∂Measure.pi (fun _ : I ⊕ J ↦ circularGaussian σ)
  have hd : 0 < d := constraintPivotMatrix_gram_det_re_pos S B hS
  have ht : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr hS)
  have hc : 0 < c := by
    have hσ' : (0 : ℝ) < (σ : ℝ) := hσ
    unfold c
    positivity
  have h : ENNReal.ofReal d * L = ENNReal.ofReal t *
      (ENNReal.ofReal e * (ENNReal.ofReal (c ^ Fintype.card J) * R)) :=
    lintegral_gaussianConstraintRow hσ S B hS s hF
  have hCancel : ENNReal.ofReal d⁻¹ * ENNReal.ofReal d = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne', ENNReal.ofReal_one]
  have hL : L = ENNReal.ofReal d⁻¹ *
      (ENNReal.ofReal t * (ENNReal.ofReal e * (ENNReal.ofReal (c ^ Fintype.card J) * R))) := by
    rw [← h,← mul_assoc,hCancel,one_mul]
  have hPow : c⁻¹ ^ Fintype.card (I ⊕ J) * c ^ Fintype.card J = c⁻¹ ^ Fintype.card I := by
    rw [Fintype.card_sum,pow_add,mul_assoc,inv_pow c (Fintype.card J),
      inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),mul_one]
  have hT : c⁻¹ ^ Fintype.card (I ⊕ J) / t * t = c⁻¹ ^ Fintype.card (I ⊕ J) :=
    div_mul_cancel₀ _ ht.ne'
  have he : 0 ≤ e := (Real.exp_pos _).le
  change ENNReal.ofReal (c⁻¹ ^ Fintype.card (I ⊕ J) / t) * L =
    ENNReal.ofReal (c⁻¹ ^ Fintype.card I * e / d) * R
  rw [hL]
  calc
    _ = ((ENNReal.ofReal (c⁻¹ ^ Fintype.card (I ⊕ J) / t) * ENNReal.ofReal t) *
        ENNReal.ofReal (c ^ Fintype.card J)) * (ENNReal.ofReal e * ENNReal.ofReal d⁻¹) * R := by
      ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ ^ Fintype.card (I ⊕ J) / t),hT,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ ^ Fintype.card (I ⊕ J)),hPow,
        ← ENNReal.ofReal_mul he,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ ^ Fintype.card I)]
      congr 2
      rw [div_eq_mul_inv,mul_assoc]

end NHBandPoisson
