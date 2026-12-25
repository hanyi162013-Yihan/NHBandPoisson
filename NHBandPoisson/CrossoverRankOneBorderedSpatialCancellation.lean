module

public import NHBandPoisson.CrossoverMixedEdgeDeterminant
public import NHBandPoisson.CrossoverBorderedSourceCovariance

/-! The normal projection disappears when the site source and the
normal border carry the same spatial weight. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

theorem det_crossoverBordered_add_normalFactors {I K : Type*}
    [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (A : Matrix I I ℂ) (B : Matrix I K ℂ) (C : Matrix K I ℂ)
    (U : Matrix K I ℂ) (V : Matrix I K ℂ) :
    (Matrix.fromBlocks (A+B*U+V*C) B C (0:Matrix K K ℂ)).det =
      (Matrix.fromBlocks A B C (0:Matrix K K ℂ)).det := by
  let L := Matrix.fromBlocks (1:Matrix I I ℂ) V 0 (1:Matrix K K ℂ)
  let R := Matrix.fromBlocks (1:Matrix I I ℂ) 0 U (1:Matrix K K ℂ)
  have hL : L.det=1 := by
    simp [L]
  have hR : R.det=1 := by
    simp [R]
  have hEq :
      L*Matrix.fromBlocks A B C (0:Matrix K K ℂ)*R =
        Matrix.fromBlocks (A+B*U+V*C) B C 0 := by
    simp only [L, R, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add]
    rw [add_right_comm]
  rw [← hEq, Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one]

set_option maxHeartbeats 1200000 in
theorem det_crossoverBordered_matchedSpatialProjection {I K : Type*}
    [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (A : Matrix (I⊕I) (I⊕I) ℂ) (S : Matrix I I ℂ)
    (P W : Matrix I K ℂ) (h : I→ℂ) (z t : ℂ) :
    let H := Matrix.diagonal h
    let Z := z • H
    let B := Matrix.fromBlocks (H*P) 0 0 W
    (Matrix.fromBlocks (A+t • ginibreResidualOffDiagonal (Z*S-Z*P*Pᴴ*S))
      B Bᴴ (0:Matrix (K⊕K) (K⊕K) ℂ)).det =
    (Matrix.fromBlocks (A+t • ginibreResidualOffDiagonal (Z*S))
      B Bᴴ (0:Matrix (K⊕K) (K⊕K) ℂ)).det := by
  intro H Z B
  let C := Pᴴ*S
  let U : Matrix (K⊕K) (I⊕I) ℂ := Matrix.fromBlocks 0 ((-t*z) • C) 0 0
  let V : Matrix (I⊕I) (K⊕K) ℂ := Matrix.fromBlocks 0 0 ((t*star z) • Cᴴ) 0
  have hProj : Z*P*Pᴴ*S=z • ((H*P)*C) := by
    simp only [Z, C, Matrix.smul_mul, Matrix.mul_assoc]
  have hBC : B*U=Matrix.fromBlocks 0 ((-t*z) • ((H*P)*C)) 0 0 := by
    simp [B, U, Matrix.fromBlocks_multiply, Matrix.mul_smul]
  have hVB : V*Bᴴ=Matrix.fromBlocks 0 0 ((t*star z) • (Cᴴ*(H*P)ᴴ)) 0 := by
    simp [B, V, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.smul_mul]
  have hMat :
      A+t • ginibreResidualOffDiagonal (Z*S-Z*P*Pᴴ*S)=
        A+t • ginibreResidualOffDiagonal (Z*S)+B*U+V*Bᴴ := by
    rw [hBC, hVB, hProj]
    ext (i|i) (j|j) <;>
      simp only [ginibreResidualOffDiagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        add_zero, Matrix.neg_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, smul_eq_mul] <;> ring
  rw [hMat]
  exact det_crossoverBordered_add_normalFactors _ B Bᴴ U V

theorem crossoverBorderedSourcePolynomial_matchedSpatialProjection {I K : Type*}
    [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (A : Matrix (I⊕I) (I⊕I) ℂ) (S : Matrix I I ℂ)
    (P W : Matrix I K ℂ) (h : I→ℂ) (z : ℂ) :
    let H := Matrix.diagonal h
    let Z := z • H
    let B := Matrix.fromBlocks (H*P) 0 0 W
    crossoverBorderedSourcePolynomial A (ginibreResidualOffDiagonal (Z*S-Z*P*Pᴴ*S)) B Bᴴ =
      crossoverBorderedSourcePolynomial A (ginibreResidualOffDiagonal (Z*S)) B Bᴴ := by
  intro H Z B
  apply Polynomial.funext
  intro t
  rw [eval_crossoverBorderedSourcePolynomial, eval_crossoverBorderedSourcePolynomial]
  exact det_crossoverBordered_matchedSpatialProjection A S P W h z t

end NHBandPoisson
