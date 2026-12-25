module

public import NHBandPoisson.CrossoverFiniteCausalBorder

/-! At nonzero bulk energy the finite compressions of the continuum
bordered matrix reduce to effective-width center compressions. The
identity applies even when the bordered determinant vanishes. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "F[" I "]" => I ⊕ I
local notation "P[" I "," J "]" => F[I] ⊕ F[J]

/-- The finite matrix, including its identity part. The scalar `r`
is the bulk radial factor and `v` is the Volterra scale. -/
def crossoverBulkBorderedMatrix {I J : Type*} [DecidableEq I]
    (r v : ℂ) (A B : Matrix I I ℂ) (L₁ L₂ : Matrix I J ℂ) (R₁ R₂ : Matrix J I ℂ) :
    Matrix P[I,J] P[I,J] ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 1 ((v/r) • A) (((3/2:ℂ)*v) • B) 1)
    (Matrix.fromBlocks (r⁻¹ • L₁) 0 0 ((3/2:ℂ) • L₂))
    (Matrix.fromBlocks R₁ 0 0 R₂)
    0

private def crossoverFunctionScale {I J : Type*} (s : ℂ) : P[I,J]→ℂ
  | .inl (.inl _) => s
  | _ => 1

private def crossoverNormalScale {I J : Type*} (s : ℂ) : P[I,J]→ℂ
  | .inr (.inl _) => s
  | _ => 1

private theorem crossoverBulkBorderedMatrix_diagonal_eq {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {s : ℂ} (hs : s≠0) (v : ℂ) (A B : Matrix I I ℂ)
    (L₁ L₂ : Matrix I J ℂ) (R₁ R₂ : Matrix J I ℂ) :
    let D₁ : Matrix P[I,J] P[I,J] ℂ := Matrix.diagonal (crossoverFunctionScale s)
    let D₂ : Matrix P[I,J] P[I,J] ℂ := Matrix.diagonal (crossoverFunctionScale s⁻¹)
    let N : Matrix P[I,J] P[I,J] ℂ := Matrix.diagonal (crossoverNormalScale s⁻¹)
    D₁*crossoverBulkBorderedMatrix (s^2) v A B L₁ L₂ R₁ R₂*D₂ =
      N*crossoverBulkBorderedMatrix 1 (v/s) A B L₁ L₂ R₁ R₂*N := by
  intro D₁ D₂ N
  ext i j
  simp only [D₁,D₂,N,Matrix.mul_diagonal,Matrix.diagonal_mul,crossoverBulkBorderedMatrix]
  rcases i with (i|i) | (i|i) <;> rcases j with (j|j) | (j|j) <;>
    simp only [crossoverFunctionScale,crossoverNormalScale,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul,mul_zero,zero_mul,one_mul,mul_one,div_one,inv_one]
    <;> field_simp [hs]

private theorem trace_crossoverBulkBorderedMatrix_sub_one {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (r v : ℂ) (A B : Matrix I I ℂ) (L₁ L₂ : Matrix I J ℂ) (R₁ R₂ : Matrix J I ℂ) :
    (crossoverBulkBorderedMatrix r v A B L₁ L₂ R₁ R₂-1).trace=-(2*(Fintype.card J:ℂ)) := by
  simp [Matrix.trace,crossoverBulkBorderedMatrix,Matrix.sub_apply,Fintype.sum_sum_type]
  ring

theorem crossoverFiniteDet₂_bulkBorderedMatrix_effectiveTime {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {s : ℂ} (hs : s≠0) (v : ℂ) (A B : Matrix I I ℂ)
    (L₁ L₂ : Matrix I J ℂ) (R₁ R₂ : Matrix J I ℂ) :
    (s^2)^Fintype.card J*crossoverFiniteDet₂ (crossoverBulkBorderedMatrix (s^2) v A B L₁ L₂ R₁ R₂-1) =
      crossoverFiniteDet₂ (crossoverBulkBorderedMatrix 1 (v/s) A B L₁ L₂ R₁ R₂-1) := by
  let X := crossoverBulkBorderedMatrix (s^2) v A B L₁ L₂ R₁ R₂
  let Y := crossoverBulkBorderedMatrix 1 (v/s) A B L₁ L₂ R₁ R₂
  let D₁ : Matrix P[I,J] P[I,J] ℂ := Matrix.diagonal (crossoverFunctionScale s)
  let D₂ : Matrix P[I,J] P[I,J] ℂ := Matrix.diagonal (crossoverFunctionScale s⁻¹)
  let N : Matrix P[I,J] P[I,J] ℂ := Matrix.diagonal (crossoverNormalScale s⁻¹)
  have hD₁ : D₁.det=s^Fintype.card I := by
    simp [D₁,crossoverFunctionScale,Matrix.det_diagonal,Fintype.prod_sum_type]
  have hD₂ : D₂.det=(s⁻¹)^Fintype.card I := by
    simp [D₂,crossoverFunctionScale,Matrix.det_diagonal,Fintype.prod_sum_type]
  have hN : N.det=(s⁻¹)^Fintype.card J := by
    simp [N,crossoverNormalScale,Matrix.det_diagonal,Fintype.prod_sum_type]
  have h := congrArg Matrix.det (crossoverBulkBorderedMatrix_diagonal_eq hs v A B L₁ L₂ R₁ R₂)
  change (D₁*X*D₂).det=(N*Y*N).det at h
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,hD₁,hD₂,hN] at h
  have hLeft : s^Fintype.card I*X.det*(s⁻¹)^Fintype.card I=X.det := by
    rw [mul_comm (s^Fintype.card I) X.det,mul_assoc,← mul_pow,mul_inv_cancel₀ hs,one_pow,mul_one]
  have hRight : (s⁻¹)^Fintype.card J*Y.det*(s⁻¹)^Fintype.card J=
      ((s^2)^Fintype.card J)⁻¹*Y.det := by
    rw [pow_two,mul_pow]
    simp only [inv_pow]
    field_simp [pow_ne_zero _ hs]
  rw [hLeft,hRight] at h
  have hD : (s^2)^Fintype.card J*X.det=Y.det := by
    rw [h,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hs)),one_mul]
  change (s^2)^Fintype.card J*crossoverFiniteDet₂ (X-1)=crossoverFiniteDet₂ (Y-1)
  unfold crossoverFiniteDet₂
  have hTrace : (X-1).trace=(Y-1).trace :=
    (trace_crossoverBulkBorderedMatrix_sub_one _ _ _ _ _ _ _ _).trans
      (trace_crossoverBulkBorderedMatrix_sub_one _ _ _ _ _ _ _ _).symm
  rw [add_comm (1:Matrix P[I,J] P[I,J] ℂ),sub_add_cancel,
    add_comm (1:Matrix P[I,J] P[I,J] ℂ),sub_add_cancel,hTrace,← mul_assoc,hD]

theorem crossoverFiniteDet₂_bulkBorderedMatrix_effectiveRatio {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {r : ℝ} (hr : 0<r) (τ : ℝ) (hτ : 0≤τ) (A B : Matrix I I ℂ)
    (L₁ L₂ : Matrix I J ℂ) (R₁ R₂ : Matrix J I ℂ) :
    (r:ℂ)^Fintype.card J*
      crossoverFiniteDet₂ (crossoverBulkBorderedMatrix r (Real.sqrt τ) A B L₁ L₂ R₁ R₂-1) =
      crossoverFiniteDet₂ (crossoverBulkBorderedMatrix 1 (Real.sqrt (τ/r)) A B L₁ L₂ R₁ R₂-1) := by
  have hs : ((Real.sqrt r:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have h := crossoverFiniteDet₂_bulkBorderedMatrix_effectiveTime hs (Real.sqrt τ:ℝ) A B L₁ L₂ R₁ R₂
  rw [← Complex.ofReal_pow,Real.sq_sqrt hr.le,← Complex.ofReal_div,← Real.sqrt_div hτ] at h
  exact h

end NHBandPoisson
