module

public import NHBandPoisson.GinibrePolarDeterminantPolynomial
public import NHBandPoisson.GinibreSupportedFlagFactors
public import NHBandPoisson.GinibreRegressionMeanEnergy
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The conditional special determinant is an exact flavor compression of the
ambient regression and covariance operators. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

private theorem det_fromBlocks_rotate {I : Type*} [Fintype I] [DecidableEq I]
    (A B C D : Matrix I I ℂ) :
    (Matrix.fromBlocks A (-B) C D).det=(Matrix.fromBlocks B A (-D) C).det := by
  let P : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks 1 1 0 1
  let Q : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks 1 0 (-1) 1
  have hP : P.det=1 := by simp [P,Matrix.det_fromBlocks_zero₂₁]
  have hQ : Q.det=1 := by simp [Q,Matrix.det_fromBlocks_zero₁₂]
  have h : P*Q*P=Matrix.fromBlocks 0 (1 : Matrix I I ℂ) (-1) 0 := by
    simp [P,Q,Matrix.fromBlocks_multiply]
  have h' : Matrix.fromBlocks A (-B) C D*(P*Q*P)=Matrix.fromBlocks B A (-D) C := by
    rw [h,Matrix.fromBlocks_multiply]
    simp
  rw [← h',Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,hP,hQ,one_mul,mul_one,mul_one]

private theorem kronecker_compress {I T F : Type*}
    [Fintype I] [Fintype F] [DecidableEq F]
    (U : Matrix I T ℂ) (B : Matrix I I ℂ) (Z : Matrix F F ℂ) :
    (Uᴴ*B*U) ⊗ₖ Z=(U ⊗ₖ (1 : Matrix F F ℂ))ᴴ*(B ⊗ₖ Z)*(U ⊗ₖ 1) := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem det_ginibreFormalSpecialMatrix_of_ambientMean_eq_flavorCompression
    {I : Type*} [Fintype I] [DecidableEq I] {L k m : ℕ}
    (E Λ : Fin L → Matrix I I ℂ) (V : Matrix I (Fin k) ℂ) (U : Matrix I (Fin m) ℂ)
    (H : Matrix I I ℂ) (z : Fin k → ℂ)
    (x y : Fin L → Matrix (Fin k) (Fin k) ℂ) (hU : Uᴴ*U=1) :
    let Q := U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
    let B := ∑ i, E i ⊗ₖ x i
    let C := ∑ i, flagRowResidualCovariance (Λ i) V ⊗ₖ y i
    let M := (1 : Matrix I I ℂ) ⊗ₖ Matrix.diagonal z - H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
    (ginibreFormalSpecialMatrix (RingHom.id ℂ) (Uᴴ*H*U) z
      (fun i ↦ Uᴴ*E i*U) (fun i ↦ flagComplementCovariance (Λ i) V U) x y).det =
      (Matrix.fromBlocks (Qᴴ*B*Q) (Qᴴ*M*Q) (-(Qᴴ*Mᴴ*Q)) (Qᴴ*C*Q)).det := by
  intro Q B C M
  let D := Uᴴ*H*U
  let S := Matrix.blockDiagonal (fun f ↦ z f • (1 : Matrix (Fin m) (Fin m) ℂ)-D)
  have hD : D=Uᴴ*H*U := rfl
  have hM : Qᴴ*M*Q=S := by
    change Qᴴ*((1 : Matrix I I ℂ) ⊗ₖ Matrix.diagonal z -
      H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))*Q=S
    rw [Matrix.mul_sub,Matrix.sub_mul,← kronecker_compress,← kronecker_compress,
      Matrix.mul_one,hU,← hD]
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : a=b
    · subst b
      simp [S,Matrix.blockDiagonal_apply,Matrix.smul_apply,
        Matrix.one_apply,smul_eq_mul]
    · simp [S,Matrix.blockDiagonal_apply,
        Matrix.one_apply_ne h,h]
  have hAdj : Qᴴ*Mᴴ*Q=Sᴴ := by
    rw [← hM,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hB : Qᴴ*B*Q=Matrix.of (fun p q : Fin m × Fin k ↦
      ∑ i, (Uᴴ*E i*U) p.1 q.1*x i p.2 q.2) := by
    unfold B
    rw [Matrix.mul_sum,Matrix.sum_mul]
    calc
      _ = ∑ i, (Uᴴ*E i*U) ⊗ₖ x i := Finset.sum_congr rfl fun i _ ↦ (kronecker_compress U _ _).symm
      _ = _ := by ext p q; simp only [Matrix.sum_apply,Matrix.of_apply,Matrix.kroneckerMap_apply]
  have hC : Qᴴ*C*Q=Matrix.of (fun p q : Fin m × Fin k ↦
      ∑ i, flagComplementCovariance (Λ i) V U p.1 q.1*y i p.2 q.2) := by
    unfold C
    rw [Matrix.mul_sum,Matrix.sum_mul]
    calc
      _ = ∑ i, (Uᴴ*flagRowResidualCovariance (Λ i) V*U) ⊗ₖ y i :=
        Finset.sum_congr rfl fun i _ ↦ (kronecker_compress U _ _).symm
      _ = _ := by ext p q; simp only [Matrix.sum_apply,Matrix.of_apply,Matrix.kroneckerMap_apply,flagComplementCovariance]
  rw [hM,hAdj,hB,hC,← det_fromBlocks_rotate]
  congr 1
  ext (p|p) (q|q) <;>
    simp only [ginibreFormalSpecialMatrix,Matrix.map_apply,Matrix.of_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.neg_apply,RingHom.id_apply,S,D,Matrix.blockDiagonal_conjTranspose]

theorem det_ginibreFormalSpecialMatrix_eq_flavorCompression
    {I : Type*} [Fintype I] [DecidableEq I] {L k m : ℕ}
    (E Λ : Fin L → Matrix I I ℂ) (V : Matrix I (Fin k) ℂ) (U : Matrix I (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ)
    (x y : Fin L → Matrix (Fin k) (Fin k) ℂ) (hU : Uᴴ*U=1) :
    let Q := U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
    let B := ∑ i, E i ⊗ₖ x i
    let C := ∑ i, flagRowResidualCovariance (Λ i) V ⊗ₖ y i
    let M := (1 : Matrix I I ℂ) ⊗ₖ Matrix.diagonal z -
      ginibreAmbientFlagMean E Λ V A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
    (ginibreFormalSpecialMatrix (RingHom.id ℂ) (ginibreProjectedFlagMean E Λ V U A) z
      (fun i ↦ Uᴴ*E i*U) (fun i ↦ flagComplementCovariance (Λ i) V U) x y).det =
      (Matrix.fromBlocks (Qᴴ*B*Q) (Qᴴ*M*Q) (-(Qᴴ*Mᴴ*Q)) (Qᴴ*C*Q)).det :=
  det_ginibreFormalSpecialMatrix_of_ambientMean_eq_flavorCompression E Λ V U
    (ginibreAmbientFlagMean E Λ V A) z x y hU

end NHBandPoisson
