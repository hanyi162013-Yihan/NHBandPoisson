module

public import NHBandPoisson.CrossoverScalarEdgeTraceLog
public import NHBandPoisson.GinibreLocalSpecialCoefficients
import Mathlib.Tactic.FieldSimp

/-! Commuting positive frame directions have scalar two-edge covariance
on each spatial eigenline. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F]
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 4000000 in
theorem ginibreLocalSpecialEdgeCovariance_real_diagonal (u v : F → ℝ) :
    let d (i : F) := 3*(u i^2+1+v i^2)
    let A := Matrix.diagonal (fun i ↦ ((1+v i^2)/d i:ℝ):F → ℂ)
    let B := Matrix.diagonal (fun i ↦ (u i*v i^2/d i:ℝ):F → ℂ)
    let D := Matrix.diagonal (fun i ↦ (v i^2*(1+u i^2)/d i:ℝ):F → ℂ)
    ginibreLocalSpecialEdgeCovariance (Matrix.diagonal (fun i ↦ (u i:ℂ)))
      (Matrix.diagonal (fun i ↦ (v i:ℂ))) = Matrix.fromBlocks A B B D := by
  intro d A B D
  let U : M := Matrix.diagonal (fun i ↦ (u i:ℂ))
  let V : M := Matrix.diagonal (fun i ↦ (v i:ℂ))
  let a (i : F) : ℂ := u i
  let b (i : F) : ℂ := (v i)^2
  let G : M := Matrix.diagonal b
  let s (i : F) : ℝ := (u i^2+1+v i^2)/3
  have hU : Uᴴ=U := by simp [U, Matrix.diagonal_conjTranspose]
  have hV : Vᴴ=V := by simp [V, Matrix.diagonal_conjTranspose]
  have hG : V*Vᴴ=G := by
    rw [hV]
    unfold V G
    rw [Matrix.diagonal_mul_diagonal]
    simp [b, pow_two]
  have hG' : Gᴴ=G := by simp [G, b, Matrix.diagonal_conjTranspose, star_pow]
  have hS : ginibreLocalSpecialWeight U V = Matrix.diagonal (fun i ↦ (s i:ℂ)) := by
    unfold ginibreLocalSpecialWeight ginibreTripleWeight
    rw [hU, hG]
    unfold U G
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp [s, b, Matrix.smul_apply]
      ring
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hZ : (Matrix.fromCols (-U) G)ᴴ = Matrix.fromRows (-U) G := by
    ext (i|i) j
    · simpa only [Matrix.conjTranspose_apply, Matrix.fromCols_apply_inl,
        Matrix.fromRows_apply_inl, Matrix.neg_apply, star_neg] using
        congrArg (fun Q : M ↦ -Q i j) hU
    · simpa only [Matrix.conjTranspose_apply, Matrix.fromCols_apply_inr,
        Matrix.fromRows_apply_inr] using congrArg (fun Q : M ↦ Q i j) hG'
  have hSI : (Matrix.diagonal (fun i ↦ (s i:ℂ)))⁻¹ =
      Matrix.diagonal (fun i ↦ (s i:ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    have hOne (i : F) : (s i:ℂ)*(s i:ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (by
        exact_mod_cast (show s i ≠ 0 from (show 0 < s i by dsimp only [s]; positivity).ne'))
    simp only [hOne, Matrix.diagonal_one]
  change ginibreLocalSpecialEdgeCovariance U V = _
  unfold ginibreLocalSpecialEdgeCovariance
  rw [hG]
  dsimp only
  rw [hZ, hS, hSI, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  have hNeg : -U = Matrix.diagonal (fun i ↦ -a i) := Matrix.diagonal_neg a
  rw [hNeg]
  unfold G
  simp only [Matrix.diagonal_mul_diagonal]
  ext (i|i) (j|j) <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      smul_eq_mul, Matrix.zero_apply] <;>
    by_cases h : i=j
  all_goals try { simp [h, Matrix.diagonal_apply_ne, Matrix.one_apply_ne, A, B, D] }
  all_goals
    subst j
    simp only [A, B, D, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      a, b, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg]
    push_cast
    have hE : ((u i:ℂ)^2+1+(v i:ℂ)^2) ≠ 0 := by
      exact_mod_cast (show u i^2+1+v i^2 ≠ 0 from (by positivity : 0 < u i^2+1+v i^2).ne')
    simp only [s, d]
    push_cast
    field_simp [hE]
    ring

end NHBandPoisson
