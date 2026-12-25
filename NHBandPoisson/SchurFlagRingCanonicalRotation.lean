module

public import NHBandPoisson.SchurFlagBlockFrameRotation
public import NHBandPoisson.SchurFlagRingDuality

/-! Independent block rotations move the ring flag into its amplitude coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] {L W k : ℕ}

def schurFlagBlockOrder (d : I ≃ Site W L) : I ≃ Fin W × Fin L :=
  d.trans (Equiv.prodComm _ _)

def schurFlagBlockRotationUnitary (d : I ≃ Site W L) (V : Fin L → ComplexUnitary (Fin W)) :
    ComplexUnitary I := by
  let e := schurFlagBlockOrder d
  let B := Matrix.blockDiagonal (fun i ↦ (V i).val)
  refine ⟨B.submatrix e e, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change B.submatrix e e * (B.submatrix e e)ᴴ = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hB : B * Bᴴ = 1 := by
    unfold B
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    simp_rw [complexUnitary_mul_conjTranspose]
    exact Matrix.blockDiagonal_one
  rw [hB,Matrix.submatrix_one_equiv]

omit [Fintype I] in
private theorem schurFlagBlockScalar_eq_blockDiagonal (d : I ≃ Site W L) (f : Fin L → ℂ) :
    Matrix.diagonal (fun r ↦ f (d r).1) =
      (Matrix.blockDiagonal (fun i ↦ f i • (1 : Matrix (Fin W) (Fin W) ℂ))).submatrix
        (schurFlagBlockOrder d) (schurFlagBlockOrder d) := by
  ext r s
  by_cases h : r=s
  · subst s
    simp [Matrix.blockDiagonal_apply,schurFlagBlockOrder]
  · by_cases hi : (d r).1 = (d s).1
    · have hj : (d r).2 ≠ (d s).2 := fun hj ↦ h (d.injective (Prod.ext hi hj))
      simp [Matrix.blockDiagonal_apply,schurFlagBlockOrder,h,hi,hj]
    · simp [Matrix.blockDiagonal_apply,schurFlagBlockOrder,h,hi]

theorem schurFlagBlockRotationUnitary_blockScalar (d : I ≃ Site W L)
    (V : Fin L → ComplexUnitary (Fin W)) (f : Fin L → ℂ) :
    let T := schurFlagBlockRotationUnitary d V
    let D := Matrix.diagonal (fun r ↦ f (d r).1)
    T.val*D*T.valᴴ = D := by
  let e := schurFlagBlockOrder d
  let M := Matrix.blockDiagonal (fun i ↦ (V i).val)
  let B := Matrix.blockDiagonal (fun i ↦ f i • (1 : Matrix (Fin W) (Fin W) ℂ))
  dsimp only
  rw [schurFlagBlockScalar_eq_blockDiagonal]
  change M.submatrix e e * B.submatrix e e * (M.submatrix e e)ᴴ = B.submatrix e e
  have hM : M*B*Mᴴ = B := by
    unfold M B
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
    simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,complexUnitary_mul_conjTranspose]
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,hM]

theorem schurFlagBlockRotationUnitary_apply (d : I ≃ Site W L)
    (V : Fin L → ComplexUnitary (Fin W)) (Q : Matrix I (Fin k) ℂ)
    (i : Fin L) (j : Fin W) (a : Fin k) :
    ((schurFlagBlockRotationUnitary d V).val*Q) (d.symm (i,j)) a =
      ((V i).val * Q.submatrix (fun j : Fin W ↦ d.symm (i,j)) id) j a := by
  let e := schurFlagBlockOrder d
  let B := Matrix.blockDiagonal (fun i ↦ (V i).val)
  have hQ : (Q.submatrix e.symm id).submatrix e id = Q := by
    simp only [Matrix.submatrix_submatrix,Equiv.symm_comp_self,Function.id_comp,Matrix.submatrix_id_id]
  change (B.submatrix e e * Q) (d.symm (i,j)) a = _
  have hM : B.submatrix e e * Q = (B * Q.submatrix e.symm id).submatrix e id := by
    conv_lhs => arg 2; rw [← hQ]
    exact Matrix.submatrix_mul_equiv B (Q.submatrix e.symm id) e e id
  rw [hM,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  have he : e (d.symm (i,j)) = (j,i) := by
    simp [e,schurFlagBlockOrder]
  have hf (p : Fin W × Fin L) : e.symm p = d.symm (p.2,p.1) := rfl
  simp only [he,hf,B,Matrix.blockDiagonal_apply,Fintype.sum_prod_type,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.submatrix_apply,id_eq]

variable {m : ℕ}
local notation "R" => Fin k ⊕ Fin m

/-- The flag rotation preserves every diagonal matrix that is constant on each band block. -/
theorem exists_schurFlagRingCanonicalRotation
    (d : R ≃ Site W L) (e : Fin k ↪ Fin W) (Q : Matrix R (Fin k) ℂ)
    (hQ : ∀ i, (schurFlagRingBlockMass d Q i).PosDef) :
    ∃ U : ComplexUnitary R, ∃ T : Fin L → Matrix (Fin k) (Fin k) ℂ,
      (∀ i, (T i).PosDef ∧ T i*T i = schurFlagRingBlockMass d Q i) ∧
      (∀ i, (U.val*Q).submatrix (schurFlagRingBlockEmbedding d i) id = (flagActiveRows e)ᴴ*T i) ∧
      (∀ f : Fin L → ℂ, U.val * Matrix.diagonal (fun r ↦ f (d r).1) * U.valᴴ =
        Matrix.diagonal (fun r ↦ f (d r).1)) := by
  let X (i : Fin L) := Q.submatrix (schurFlagRingBlockEmbedding d i) id
  have hMass (i : Fin L) : schurFlagRingBlockMass d Q i = (X i)ᴴ * X i := by
    unfold schurFlagRingBlockMass flagConstraintCovariance X
    rw [← flagActiveRows_mul,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hX (i : Fin L) : ((X i)ᴴ * X i).PosDef := hMass i ▸ hQ i
  choose V T hT hTT hV using fun i ↦ exists_schurFlagBlockRotation e (X i) (hX i)
  let U := schurFlagBlockRotationUnitary d V
  refine ⟨U,T,fun i ↦ ⟨hT i,(hTT i).trans (hMass i).symm⟩,?_,?_⟩
  · intro i
    rw [← hV i]
    ext j a
    exact schurFlagBlockRotationUnitary_apply d V Q i j a
  · intro f
    exact schurFlagBlockRotationUnitary_blockScalar d V f

end NHBandPoisson
