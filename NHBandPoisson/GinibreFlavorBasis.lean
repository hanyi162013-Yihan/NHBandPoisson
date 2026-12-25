module

public import NHBandPoisson.GinibreDualityFlavorMatrices
public import NHBandPoisson.ComplexUnitaryHaar
public import NHBandPoisson.GinibrePolarDeterminantPolynomial

/-! The flavor determinant is independent of the orthonormal basis of the complementary space. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate BigOperators

namespace NHBandPoisson

variable {P S : Type*} [Fintype P] [DecidableEq P] [Fintype S] {k : ℕ}

private def ginibreFlavorEntries (H : Fin k → Fin k → Matrix P P ℂ) :
    Matrix (P × Fin k) (P × Fin k) ℂ :=
  Matrix.of (fun p q ↦ H p.2 q.2 p.1 q.1)

omit [DecidableEq P] in
private theorem blockDiagonal_const_mul_ginibreFlavorEntries
    (T : Matrix P P ℂ) (H : Fin k → Fin k → Matrix P P ℂ) :
    (Matrix.blockDiagonal (fun _ : Fin k ↦ T)) * ginibreFlavorEntries H =
      ginibreFlavorEntries (fun a b ↦ T * H a b) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.mul_apply,ginibreFlavorEntries,Matrix.of_apply,Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [DecidableEq P] in
private theorem ginibreFlavorEntries_mul_blockDiagonal_const
    (T : Matrix P P ℂ) (H : Fin k → Fin k → Matrix P P ℂ) :
    ginibreFlavorEntries H * (Matrix.blockDiagonal (fun _ : Fin k ↦ T)) =
      ginibreFlavorEntries (fun a b ↦ H a b * T) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.mul_apply,ginibreFlavorEntries,Matrix.of_apply,Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [Fintype P] in
private theorem ginibreDualityFlavorCovarianceMatrix_entries
    (D : Matrix P P ℂ) (z : Fin k → ℂ) (E B : S → Matrix P P ℂ)
    (ξ : S × (Fin k × Fin k) → ℂ) :
    ginibreDualityFlavorCovarianceMatrix D z E B ξ =
      Matrix.fromBlocks
        (Matrix.blockDiagonal (fun a ↦ z a • (1 : Matrix P P ℂ) - D))
        (ginibreFlavorEntries (fun a b ↦ -∑ i, ξ (i,(a,b)) • E i))
        (ginibreFlavorEntries (fun a b ↦ ∑ i, conj (ξ (i,(b,a))) • B i))
        (Matrix.blockDiagonal (fun a ↦ (z a • (1 : Matrix P P ℂ) - D)ᴴ)) := by
  unfold ginibreDualityFlavorCovarianceMatrix
  congr 1 <;> ext ⟨i,a⟩ ⟨j,b⟩ <;>
    simp only [ginibreFlavorEntries,Matrix.of_apply,Matrix.neg_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,mul_comm]

private def ginibreFlavorBasisMatrix (T : Matrix P P ℂ) (k : ℕ) :
    Matrix (GinibreFlavorIndex P k) (GinibreFlavorIndex P k) ℂ :=
  let C := Matrix.blockDiagonal (fun _ : Fin k ↦ T)
  Matrix.fromBlocks C 0 0 C

omit [Fintype S] in
private theorem ginibreFlavorBasisMatrix_gram (T : ComplexUnitary P) (k : ℕ) :
    (ginibreFlavorBasisMatrix T.val k)ᴴ * ginibreFlavorBasisMatrix T.val k = 1 := by
  unfold ginibreFlavorBasisMatrix
  dsimp only
  rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,complexUnitary_conjTranspose_mul T]
  change Matrix.fromBlocks (Matrix.blockDiagonal (1 : Fin k → Matrix P P ℂ)) 0 0
    (Matrix.blockDiagonal (1 : Fin k → Matrix P P ℂ)) = 1
  rw [Matrix.blockDiagonal_one]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

set_option maxHeartbeats 2400000 in
private theorem ginibreDualityFlavorCovarianceMatrix_changeBasis (T : ComplexUnitary P)
    (D : Matrix P P ℂ) (z : Fin k → ℂ) (E B : S → Matrix P P ℂ)
    (ξ : S × (Fin k × Fin k) → ℂ) :
    ginibreDualityFlavorCovarianceMatrix (T.valᴴ*D*T.val) z
      (fun i ↦ T.valᴴ*E i*T.val) (fun i ↦ T.valᴴ*B i*T.val) ξ =
    (ginibreFlavorBasisMatrix T.val k)ᴴ * ginibreDualityFlavorCovarianceMatrix D z E B ξ *
      (ginibreFlavorBasisMatrix T.val k) := by
  rw [ginibreDualityFlavorCovarianceMatrix_entries,ginibreDualityFlavorCovarianceMatrix_entries]
  simp only [ginibreFlavorBasisMatrix,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.blockDiagonal_conjTranspose,blockDiagonal_const_mul_ginibreFlavorEntries,
    ginibreFlavorEntries_mul_blockDiagonal_const,← Matrix.blockDiagonal_mul]
  congr 1
  · congr 1
    funext a
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,complexUnitary_conjTranspose_mul T]
  · congr 1
    funext a b
    simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
      Matrix.smul_mul]
  · congr 1
    funext a b
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  · congr 1
    funext a
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,complexUnitary_conjTranspose_mul T,Matrix.mul_assoc]

theorem det_ginibreDualityFlavorCovarianceMatrix_changeBasis (T : ComplexUnitary P)
    (D : Matrix P P ℂ) (z : Fin k → ℂ) (E B : S → Matrix P P ℂ)
    (ξ : S × (Fin k × Fin k) → ℂ) :
    (ginibreDualityFlavorCovarianceMatrix (T.valᴴ*D*T.val) z
      (fun i ↦ T.valᴴ*E i*T.val) (fun i ↦ T.valᴴ*B i*T.val) ξ).det =
      (ginibreDualityFlavorCovarianceMatrix D z E B ξ).det := by
  rw [ginibreDualityFlavorCovarianceMatrix_changeBasis,Matrix.det_mul,Matrix.det_mul,mul_right_comm]
  rw [← Matrix.det_mul,ginibreFlavorBasisMatrix_gram,Matrix.det_one,one_mul]

private theorem ginibreFormalSpecialMatrix_entries {L m k : ℕ}
    (D : Matrix (Fin m) (Fin m) ℂ) (z : Fin k → ℂ)
    (E B : Fin L → Matrix (Fin m) (Fin m) ℂ) (x y : Fin L → Matrix (Fin k) (Fin k) ℂ) :
    ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B x y =
      Matrix.fromBlocks
        (Matrix.blockDiagonal (fun a ↦ z a • (1 : Matrix (Fin m) (Fin m) ℂ) - D))
        (ginibreFlavorEntries (fun a b ↦ -∑ i, x i a b • E i))
        (ginibreFlavorEntries (fun a b ↦ ∑ i, y i a b • B i))
        (Matrix.blockDiagonal (fun a ↦ (z a • (1 : Matrix (Fin m) (Fin m) ℂ) - D)ᴴ)) := by
  unfold ginibreFormalSpecialMatrix
  ext (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) <;>
    simp only [ginibreFlavorEntries, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, RingHom.id_apply,
      Matrix.of_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

set_option maxHeartbeats 3100000 in
theorem det_ginibreFormalSpecialMatrix_changeBasis {L m k : ℕ} (T : ComplexUnitary (Fin m))
    (D : Matrix (Fin m) (Fin m) ℂ) (z : Fin k → ℂ)
    (E B : Fin L → Matrix (Fin m) (Fin m) ℂ) (x y : Fin L → Matrix (Fin k) (Fin k) ℂ) :
    (ginibreFormalSpecialMatrix (RingHom.id ℂ) (T.valᴴ*D*T.val) z
      (fun i ↦ T.valᴴ*E i*T.val) (fun i ↦ T.valᴴ*B i*T.val) x y).det =
      (ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B x y).det := by
  have h :
      ginibreFormalSpecialMatrix (RingHom.id ℂ) (T.valᴴ*D*T.val) z
        (fun i ↦ T.valᴴ*E i*T.val) (fun i ↦ T.valᴴ*B i*T.val) x y =
      (ginibreFlavorBasisMatrix T.val k)ᴴ * ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B x y *
        ginibreFlavorBasisMatrix T.val k := by
    rw [ginibreFormalSpecialMatrix_entries, ginibreFormalSpecialMatrix_entries]
    simp only [ginibreFlavorBasisMatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.blockDiagonal_conjTranspose, blockDiagonal_const_mul_ginibreFlavorEntries,
      ginibreFlavorEntries_mul_blockDiagonal_const, ← Matrix.blockDiagonal_mul]
    congr 1
    · congr 1
      funext a
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, complexUnitary_conjTranspose_mul T]
    · congr 1
      funext a b
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    · congr 1
      funext a b
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    · congr 1
      funext a
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, complexUnitary_conjTranspose_mul T, Matrix.mul_assoc]
  rw [h, Matrix.det_mul, Matrix.det_mul, mul_right_comm]
  rw [← Matrix.det_mul, ginibreFlavorBasisMatrix_gram, Matrix.det_one, one_mul]

end NHBandPoisson
