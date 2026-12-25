module

public import NHBandPoisson.GinibreSpecialPairedJacobi
public import NHBandPoisson.GinibreBorderedDeterminantBound

/-! The signed normal-border identity holds across singular
matrices, so it can be used before the exact radial integration. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem det_crossoverBorder_transform {A U : Type*} [Fintype A] [Fintype U]
    [DecidableEq A] [DecidableEq U] (L T R : Matrix A A ℂ)
    (P : Matrix A U ℂ) (Q : Matrix U A ℂ) :
    (Matrix.fromBlocks (L*T*R) (L*P) (Q*R) (0 : Matrix U U ℂ)).det =
      L.det*R.det*(Matrix.fromBlocks T P Q (0 : Matrix U U ℂ)).det := by
  let L₁ := Matrix.fromBlocks L 0 0 (1 : Matrix U U ℂ)
  let R₁ := Matrix.fromBlocks R 0 0 (1 : Matrix U U ℂ)
  have h : L₁*Matrix.fromBlocks T P Q (0 : Matrix U U ℂ)*R₁ =
      Matrix.fromBlocks (L*T*R) (L*P) (Q*R) 0 := by
    simp only [L₁,R₁,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.one_mul,Matrix.mul_one,add_zero,zero_add]
  rw [← h,Matrix.det_mul,Matrix.det_mul]
  simp only [L₁,R₁,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  ring

def crossoverNormalBorderSwap (I J : Type*) : Equiv.Perm ((I ⊕ J) ⊕ J) :=
  (Equiv.sumAssoc I J J).trans (((Equiv.refl I).sumCongr (Equiv.sumComm J J)).trans
    (Equiv.sumAssoc I J J).symm)

def crossoverNormalBorderSign (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] : ℂ :=
  ((Equiv.Perm.sign (crossoverNormalBorderSwap I J) : ℤˣ) : ℤ)

theorem norm_crossoverNormalBorderSign : ‖crossoverNormalBorderSign I J‖ = 1 := by
  rw [crossoverNormalBorderSign,Complex.norm_intCast,abs_unit_intCast]

theorem det_crossoverNormalBorder_compression
    (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) (P : Matrix (I ⊕ J) I ℂ) (W : Matrix (I ⊕ J) J ℂ)
    (hU : Matrix.fromCols P W ∈ Matrix.unitaryGroup (I ⊕ J) ℂ) :
    (Pᴴ*A*P).det = crossoverNormalBorderSign I J *
      (Matrix.fromBlocks A W Wᴴ (0 : Matrix J J ℂ)).det := by
  let U := Matrix.fromCols P W
  let N := Matrix.fromRows (0 : Matrix I J ℂ) (1 : Matrix J J ℂ)
  let T := Uᴴ*A*U
  have hU₁ : Uᴴ*U=1 := Unitary.star_mul_self_of_mem hU
  have hW : U*N=W := by
    simp only [U,N,Matrix.fromCols_mul_fromRows,Matrix.mul_zero,Matrix.mul_one,zero_add]
  have hN : Uᴴ*W=N := by rw [← hW,← Matrix.mul_assoc,hU₁,Matrix.one_mul]
  have hN' : Wᴴ*U=Nᴴ := by rw [← hN,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hDet : Uᴴ.det*U.det = 1 := by rw [← Matrix.det_mul,hU₁,Matrix.det_one]
  have hB : (Matrix.fromBlocks T N Nᴴ (0 : Matrix J J ℂ)).det =
      (Matrix.fromBlocks A W Wᴴ (0 : Matrix J J ℂ)).det := by
    have h := det_crossoverBorder_transform Uᴴ A U W Wᴴ
    rw [hN,hN',hDet,one_mul] at h
    exact h
  let B := Matrix.fromBlocks T N Nᴴ (0 : Matrix J J ℂ)
  let σ := crossoverNormalBorderSwap I J
  have hBlk : B.submatrix id σ = Matrix.fromBlocks
      (Matrix.fromBlocks (T.submatrix Sum.inl Sum.inl) 0 (T.submatrix Sum.inr Sum.inl) (1 : Matrix J J ℂ))
      (Matrix.fromRows (T.submatrix Sum.inl Sum.inr) (T.submatrix Sum.inr Sum.inr))
      0 (1 : Matrix J J ℂ) := by
    ext ((i|i)|i) ((j|j)|j)
    all_goals simp [B,σ,crossoverNormalBorderSwap,N,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,Matrix.conjTranspose_apply]
    · change star ((1 : Matrix J J ℂ) j i) = _
      rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_one]
  have hComp : T.submatrix Sum.inl Sum.inl = Pᴴ*A*P := by
    have h : T=Matrix.fromBlocks (Pᴴ*A*P) (Pᴴ*A*W) (Wᴴ*A*P) (Wᴴ*A*W) := by
      unfold T U
      rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul,
        Matrix.fromRows_mul_fromCols]
    exact congrArg Matrix.toBlocks₁₁ h
  have hX := Matrix.det_permute' σ B
  rw [hBlk,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,
    mul_one,mul_one,hComp] at hX
  exact hX.trans (congrArg (crossoverNormalBorderSign I J*·) hB)

theorem det_crossoverPairedNormalBorder_compression
    (A : Matrix ((I ⊕ J) ⊕ (I ⊕ J)) ((I ⊕ J) ⊕ (I ⊕ J)) ℂ)
    (P Q : Matrix (I ⊕ J) I ℂ) (V W : Matrix (I ⊕ J) J ℂ)
    (hPV : Matrix.fromCols P V ∈ Matrix.unitaryGroup (I ⊕ J) ℂ)
    (hQW : Matrix.fromCols Q W ∈ Matrix.unitaryGroup (I ⊕ J) ℂ) :
    let F := Matrix.fromBlocks P 0 0 Q
    let G := Matrix.fromBlocks V 0 0 W
    Gᴴ*G=1 ∧ (Fᴴ*A*F).det = crossoverNormalBorderSign (I ⊕ I) (J ⊕ J) *
      (Matrix.fromBlocks A G Gᴴ (0 : Matrix (J ⊕ J) (J ⊕ J) ℂ)).det := by
  intro F G
  let e := ginibrePairedFrameOrder I J
  let A' := A.submatrix e e
  let F' := F.submatrix e id
  let G' := G.submatrix e id
  let U := Matrix.fromBlocks (Matrix.fromCols P V) 0 0 (Matrix.fromCols Q W)
  have hU : Uᴴ*U=1 := by
    have h₁ : (Matrix.fromCols P V)ᴴ*(Matrix.fromCols P V)=1 := Unitary.star_mul_self_of_mem hPV
    have h₂ : (Matrix.fromCols Q W)ᴴ*(Matrix.fromCols Q W)=1 := Unitary.star_mul_self_of_mem hQW
    simp [U,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,h₁,h₂]
  have hU' : Matrix.fromCols F' G' ∈ Matrix.unitaryGroup ((I ⊕ I) ⊕ (J ⊕ J)) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have h : Matrix.fromCols F' G'=U.submatrix e e := by
      ext ((i|i)|(j|j)) ((x|x)|(y|y)) <;> rfl
    change (Matrix.fromCols F' G')ᴴ*Matrix.fromCols F' G'=1
    rw [h]
    simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hU,Matrix.submatrix_one_equiv]
  have hG : Gᴴ*G=1 := by
    have h₁ : (Matrix.fromCols P V)ᴴ*(Matrix.fromCols P V)=1 := Unitary.star_mul_self_of_mem hPV
    have h₂ : (Matrix.fromCols Q W)ᴴ*(Matrix.fromCols Q W)=1 := Unitary.star_mul_self_of_mem hQW
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at h₁ h₂
    have hVV := congrArg Matrix.toBlocks₂₂ h₁
    have hWW := congrArg Matrix.toBlocks₂₂ h₂
    simp only [Matrix.toBlocks_fromBlocks₂₂,← Matrix.fromBlocks_one] at hVV hWW
    simp [G,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,hVV,hWW]
  refine ⟨hG,?_⟩
  have h := det_crossoverNormalBorder_compression A' F' G' hU'
  have hB : Matrix.fromBlocks A' G' G'ᴴ (0 : Matrix (J ⊕ J) (J ⊕ J) ℂ) =
      (Matrix.fromBlocks A G Gᴴ 0).submatrix (e.sumCongr (Equiv.refl _)) (e.sumCongr (Equiv.refl _)) := by
    ext (i|i) (j|j) <;> rfl
  simpa only [hB,A',F',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,Matrix.det_submatrix_equiv_self] using h

end NHBandPoisson
