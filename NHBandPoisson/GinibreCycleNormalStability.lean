module

public import NHBandPoisson.GinibreCycleNormalFrames
public import NHBandPoisson.GinibrePeriodicSparseNorm
public import NHBandPoisson.GinibreCompressionReindex
public import NHBandPoisson.GinibreBlockOperatorNorm

/-! Operator norm control of the cycle frame and both raw normal
columns from the height tube. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "A" n => ((J × Fin n) ⊕ J)
local notation "M" => Matrix J J ℂ

theorem l2_norm_ginibreCycleBlockDiagonal_le (l : ℕ) (H : Fin (l+1) → M) {ε : ℝ}
    (hε : 0≤ε) (hH : ∀ i, ‖H i‖≤ε) :
    ‖Matrix.blockDiagonal H‖≤(Fintype.card J:ℝ)*ε := by
  let e := Equiv.prodComm (Fin (l+1)) J
  let B := (Matrix.blockDiagonal H).submatrix e e
  have hEntry (i j : Fin (l+1) × J) : B i j=if i.1=j.1 then H i.1 i.2 j.2 else 0 := by
    change Matrix.blockDiagonal H (i.2,i.1) (j.2,j.1)=_
    exact Matrix.blockDiagonal_apply H _ _
  have hBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) 0 B := by
    intro i j h
    rw [hEntry,ite_eq_right]
    intro he
    change 0<cyclicBlockDistance i.1 j.1 at h
    rw [he,cyclicBlockDistance_self] at h
    omega
  have hP (i j : Fin (l+1) × J) : ‖B i j‖≤ε := by
    rw [hEntry]
    split_ifs
    · exact (norm_entry_le_ginibreL2OperatorNorm (H i.1) i.2 j.2).trans (hH i.1)
    · simpa only [norm_zero] using hε
  rw [← ginibreL2OperatorNorm_submatrix_equiv (Matrix.blockDiagonal H) e]
  simpa only [Nat.cast_zero,mul_zero,zero_add,one_mul] using
    l2_norm_ginibrePeriodicBand_le B hBand hε hP

theorem norm_ginibreCycleFrameAdjoint_sub_one_le (l : ℕ) (H : Fin (l+1) → M) {ε : ℝ}
    (hε : 0≤ε) (hH : ∀ i, ‖H i-1‖≤ε) :
    ‖ginibreCycleFrameAdjoint l H-1‖≤(Fintype.card J:ℝ)*ε := by
  let e := ginibreCycleModeEquiv l J
  let F (i : Fin (l+1)) := H i-1
  have hBlock : Matrix.blockDiagonal F=Matrix.blockDiagonal H-1 := by
    change Matrix.blockDiagonal (H-(fun _ ↦ 1))=_
    rw [Matrix.blockDiagonal_sub]
    have hI : Matrix.blockDiagonal (fun _ : Fin (l+1) ↦ (1:M))=1 :=
      Matrix.blockDiagonal_one
    rw [hI]
  have he : ginibreCycleFrameAdjoint l H-1=(Matrix.blockDiagonal F)ᴴ.submatrix e e := by
    rw [hBlock,Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
    have hI : (1:Matrix (J×Fin (l+1)) (J×Fin (l+1)) ℂ).submatrix e e=1 :=
      Matrix.submatrix_one_equiv e
    change ginibreCycleFrameAdjoint l H-1 =
      ((Matrix.blockDiagonal H)ᴴ).submatrix e e-(1:Matrix (J×Fin (l+1)) (J×Fin (l+1)) ℂ).submatrix e e
    rw [hI]
    rfl
  rw [he,ginibreL2OperatorNorm_submatrix_equiv,Matrix.l2_opNorm_conjTranspose]
  exact l2_norm_ginibreCycleBlockDiagonal_le l F hε hH

def ginibreCycleRawPairedNormals (l : ℕ) (H : Fin (l+1) → M) :
    Matrix ((A l) ⊕ (A l)) (J ⊕ J) ℂ :=
  let S := ginibreCycleFrameAdjoint l H
  let v := ginibreCycleNormalColumns (J:=J) l
  Matrix.fromBlocks (S*v) 0 0 (S⁻¹ᴴ*v)

def ginibreCycleFlatPairedNormals (l : ℕ) (J : Type*) [Fintype J] [DecidableEq J] :
    Matrix (((J × Fin l) ⊕ J) ⊕ ((J × Fin l) ⊕ J)) (J ⊕ J) ℂ :=
  let v := ginibreCycleNormalColumns (J:=J) l
  Matrix.fromBlocks v 0 0 v

theorem ginibreCycleFlatPairedNormals_gram (l : ℕ) :
    (ginibreCycleFlatPairedNormals l J)ᴴ*ginibreCycleFlatPairedNormals l J=1 := by
  unfold ginibreCycleFlatPairedNormals
  simp only [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,ginibreCycleNormalColumns_gram,Matrix.fromBlocks_one]

theorem norm_ginibreCycleRawPairedNormals_sub_flat_le [Nonempty J]
    (l : ℕ) (H : Fin (l+1) → M) :
    let S := ginibreCycleFrameAdjoint l H
    ‖ginibreCycleRawPairedNormals l H-ginibreCycleFlatPairedNormals l J‖≤
      ‖S-1‖+‖S⁻¹-1‖ := by
  intro S
  let v := ginibreCycleNormalColumns (J:=J) l
  let W₀ := ginibreCycleFlatPairedNormals l J
  let D := Matrix.fromBlocks S 0 0 S⁻¹ᴴ
  have hW : ‖W₀‖=1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self W₀
    rw [show W₀ᴴ*W₀=1 from ginibreCycleFlatPairedNormals_gram (J:=J) l,norm_one,← pow_two] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h.symm)
  have he : ginibreCycleRawPairedNormals l H=D*W₀ := by
    simp only [ginibreCycleRawPairedNormals,ginibreCycleFlatPairedNormals,D,W₀,S,v,
      Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  have hD : D-1=Matrix.fromBlocks (S-1) 0 0 (S⁻¹ᴴ-1) := by
    rw [← Matrix.fromBlocks_one]
    ext (i|i) (j|j) <;> simp [D,Matrix.one_apply]
  rw [show ginibreCycleRawPairedNormals l H-W₀=(D-1)*W₀ by rw [he,Matrix.sub_mul,Matrix.one_mul]]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [hW,mul_one,hD]
  have h := l2_norm_ginibreFromBlocks_le (S-1) 0 0 (S⁻¹ᴴ-1)
  have ha : ‖S⁻¹ᴴ-1‖=‖S⁻¹-1‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose (S⁻¹-1),Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
  simpa only [norm_zero,add_zero,ha] using h

end NHBandPoisson
