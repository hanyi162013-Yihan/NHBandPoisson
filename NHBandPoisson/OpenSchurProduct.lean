module

public import NHBandPoisson.OpenSchurStep
public import NHBandPoisson.MatrixSquareMassProducts

/-! The endpoint inverse of an open path factors through successive
diagonal Schur inverses and its directed joining blocks. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def openPathSupportedMatrix (A : BandMatrix W n) : Prop :=
  ∀ i j : Site W n, ¬OpenAdjacent i.1 j.1 → A i j=0

theorem openAdjacent_succ_succ_iff (i j : Fin n) : OpenAdjacent i.succ j.succ ↔ OpenAdjacent i j := by
  simp only [OpenAdjacent,Fin.succ_inj,Fin.val_succ,Nat.add_right_cancel_iff]

theorem openPathSupportedMatrix_tail {A : BandMatrix W (n+1)} (h : openPathSupportedMatrix A) :
    openPathSupportedMatrix (openTailMatrix A) := by
  intro i j hij
  exact h _ _ (fun h ↦ hij ((openAdjacent_succ_succ_iff i.1 j.1).mp h))

def openTailDetNonzero (W : ℕ) : (n : ℕ) → BandMatrix W (n+1) → Prop
  | 0,A => A.det≠0
  | n+1,A => A.det≠0 ∧ openTailDetNonzero W n (openTailMatrix A)

theorem openTailDetNonzero.det_ne_zero {A : BandMatrix W (n+1)} (h : openTailDetNonzero W n A) :
    A.det≠0 := by
  cases n
  · exact h
  · exact h.1

noncomputable def openLeadingSchur (A : BandMatrix W (n+1)) : Matrix (Fin W) (Fin W) ℂ :=
  let B := A.submatrix (fun r : Fin W ↦ ((0 : Fin (n+1)),r)) (openTailSite (W := W))
  let C := A.submatrix (openTailSite (W := W)) (fun r : Fin W ↦ ((0 : Fin (n+1)),r))
  (extractBlock A 0 0-B*(openTailMatrix A)⁻¹*C)⁻¹

noncomputable def openSuccessiveSchur (W : ℕ) : (n : ℕ) → Fin (n+1) → BandMatrix W (n+1) → Matrix (Fin W) (Fin W) ℂ
  | 0,_,A => openLeadingSchur A
  | n+1,i,A => Fin.cases (openLeadingSchur A) (fun j ↦ openSuccessiveSchur W n j (openTailMatrix A)) i

@[simp] theorem openSuccessiveSchur_zero (A : BandMatrix W (n+1)) :
    openSuccessiveSchur W n 0 A=openLeadingSchur A := by cases n <;> rfl

@[simp] theorem openSuccessiveSchur_succ (A : BandMatrix W (n+2)) (j : Fin (n+1)) :
    openSuccessiveSchur W (n+1) j.succ A=openSuccessiveSchur W n j (openTailMatrix A) := rfl

def openForwardBlock (A : BandMatrix W (n+1)) (e : Fin n) : Matrix (Fin W) (Fin W) ℂ :=
  extractBlock A e.castSucc e.succ

theorem openForwardBlock_tail (A : BandMatrix W (n+2)) (e : Fin n) :
    openForwardBlock (openTailMatrix A) e = openForwardBlock A e.succ := by
  ext i j
  change A (e.castSucc.succ,i) (e.succ.succ,j)=A (e.succ.castSucc,i) (e.succ.succ,j)
  rw [Fin.succ_castSucc]

/-- The deterministic squared Frobenius bound before conditioning on the
independent Gaussian diagonal blocks. -/
theorem matrixSquareMass_openCorner_le_schurProduct (A : BandMatrix W (n+1))
    (hS : openPathSupportedMatrix A) (hD : openTailDetNonzero W n A) :
    matrixSquareMass (extractBlock A⁻¹ 0 (Fin.last n)) ≤
      (∏ i : Fin (n+1), matrixSquareMass (openSuccessiveSchur W n i A)) *
        ∏ e : Fin n, matrixSquareMass (openForwardBlock A e) := by
  induction n with
  | zero =>
    have hT : (openTailMatrix A : BandMatrix W 0).det≠0 := by simp
    have h0 : extractBlock A⁻¹ 0 0=openLeadingSchur A := openResolvent_firstBlock_diagonal A hD hT
    have hProd : (∏ i : Fin (0+1), matrixSquareMass (openSuccessiveSchur W 0 i A)) =
        matrixSquareMass (openLeadingSchur A) := by
      rw [Fin.prod_univ_succ]
      simp
    rw [Fin.last_zero,h0,hProd]
    simp
  | succ n ih =>
    let T := (openTailMatrix A : BandMatrix W (n+1))
    let U := openLeadingSchur A
    let B := openForwardBlock A (0 : Fin (n+1))
    let F := extractBlock T⁻¹ 0 (Fin.last n)
    let D := ∏ i : Fin (n+1), matrixSquareMass (openSuccessiveSchur W n i T)
    let R := ∏ e : Fin n, matrixSquareMass (openForwardBlock T e)
    have hd : A.det≠0 := hD.1
    have ht : T.det≠0 := hD.2.det_ne_zero
    have h0 : extractBlock A⁻¹ 0 0=U := openResolvent_firstBlock_diagonal A hd ht
    rw [← Fin.succ_last,openResolvent_firstBlock_step A hS hd ht,h0,matrixSquareMass_neg]
    change matrixSquareMass (U*B*F) ≤ _
    calc
      _ ≤ (matrixSquareMass U*matrixSquareMass B)*matrixSquareMass F :=
        (matrixSquareMass_mul_le (U*B) F).trans
          (mul_le_mul_of_nonneg_right (matrixSquareMass_mul_le U B) (matrixSquareMass_nonneg F))
      _ ≤ (matrixSquareMass U*matrixSquareMass B)*(D*R) :=
        mul_le_mul_of_nonneg_left (ih T (openPathSupportedMatrix_tail hS) hD.2)
          (mul_nonneg (matrixSquareMass_nonneg U) (matrixSquareMass_nonneg B))
      _ = _ := by
        have hDProd : (∏ i : Fin (n+1), matrixSquareMass (openSuccessiveSchur W (n+1) i.succ A))=D :=
          Finset.prod_congr rfl fun i _ ↦ congrArg matrixSquareMass (openSuccessiveSchur_succ A i)
        have hRProd : (∏ i : Fin n, matrixSquareMass (openForwardBlock A i.succ))=R :=
          Finset.prod_congr rfl fun i _ ↦ congrArg matrixSquareMass (openForwardBlock_tail A i).symm
        rw [Fin.prod_univ_succ (fun i : Fin (n+2) ↦ matrixSquareMass (openSuccessiveSchur W (n+1) i A)),
          Fin.prod_univ_succ (fun e : Fin (n+1) ↦ matrixSquareMass (openForwardBlock A e)),
          hDProd,hRProd,openSuccessiveSchur_zero]
        change _ = (matrixSquareMass U*D)*(matrixSquareMass B*R)
        ring

end NHBandPoisson
