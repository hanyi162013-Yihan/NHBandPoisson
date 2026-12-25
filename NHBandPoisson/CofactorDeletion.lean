module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Deleting a row and a column and matching the remaining indices by
a swap gives the cofactor, up to a sign. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem adjugate_diag_eq_det_delete (A : Matrix I I ℂ) (r : I) :
    A.adjugate r r=(A.submatrix
      (Subtype.val : {j : I // j≠r} → I) (Subtype.val : {j : I // j≠r} → I)).det := by
  classical
  let J := {j : I // j≠r}
  let n := Fintype.card J
  let t : Fin n ≃ J := (Fintype.equivFin J).symm
  let e : Fin (n+1) ≃ I :=
    (finSuccEquiv' (0:Fin (n+1))).trans ((Equiv.optionCongr t).trans (Equiv.optionSubtypeNe r))
  have h₀ : e 0=r := by simp [e,finSuccEquiv'_at,Equiv.optionSubtypeNe]
  have h₁ (j : Fin n) : e ((0:Fin (n+1)).succAbove j)=(t j).val := by
    change Equiv.optionSubtypeNe r ((Equiv.optionCongr t)
      (finSuccEquiv' (0:Fin (n+1)) ((0:Fin (n+1)).succAbove j)))=(t j).val
    rw [finSuccEquiv'_succAbove]
    rfl
  let M := A.submatrix e e
  have hM : M.adjugate (0:Fin (n+1)) 0=A.adjugate r r := by
    rw [Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply,h₀]
  rw [← hM,Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero,add_zero,pow_zero,one_mul]
  let B := A.submatrix (Subtype.val : J → I) (Subtype.val : J → I)
  have hEq : M.submatrix ((0:Fin (n+1)).succAbove) ((0:Fin (n+1)).succAbove)=B.submatrix t t := by
    apply Matrix.ext
    intro j k
    change A (e ((0:Fin (n+1)).succAbove j)) (e ((0:Fin (n+1)).succAbove k))=A (t j).val (t k).val
    rw [h₁,h₁]
  rw [hEq,Matrix.det_submatrix_equiv_self]

theorem norm_adjugate_eq_norm_det_delete (A : Matrix I I ℂ) (r c : I) :
    ‖A.adjugate c r‖=‖(A.submatrix (Subtype.val : {j : I // j≠r} → I)
      (fun k : {j : I // j≠r} ↦ Equiv.swap r c k.val)).det‖ := by
  let e := Equiv.swap r c
  let B := A.submatrix id e
  have hRow : B.updateRow r (Pi.single r 1)=(A.updateRow r (Pi.single c 1)).submatrix id e := by
    apply Matrix.ext
    intro i j
    by_cases hi : i=r
    · subst i
      have hE : e j=c ↔ j=r := by rw [← show e r=c from Equiv.swap_apply_left r c,e.injective.eq_iff]
      simp [Matrix.updateRow_apply,Pi.single_apply,hE]
    · simp [B,Matrix.updateRow_apply,hi]
  have hN : ‖B.adjugate r r‖=‖A.adjugate c r‖ := by
    rw [Matrix.adjugate_apply,Matrix.adjugate_apply,hRow,Matrix.det_permute',norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  rw [← hN,adjugate_diag_eq_det_delete]
  rfl

end NHBandPoisson
