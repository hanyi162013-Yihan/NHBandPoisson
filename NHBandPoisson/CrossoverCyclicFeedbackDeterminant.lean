module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! The determinant of a cyclic first-order block recursion reduces to
the determinant of its one-cycle transfer matrix. -/

@[expose] public noncomputable section

open Matrix OrderDual
open scoped BigOperators

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

private def crossoverOpenRecursion {n : ℕ} (C : Fin (n+1)→Matrix I I R) :
    Matrix (Fin (n+1)×I) (Fin (n+1)×I) R :=
  1-Matrix.of (fun i j ↦ if j.1.val+1=i.1.val then C i.1 i.2 j.2 else 0)

private def crossoverInitialColumn (n : ℕ) : Matrix (Fin (n+1)×I) I R :=
  Matrix.of fun i j ↦ if i.1=0 then (1 : Matrix I I R) i.2 j else 0

private def crossoverTerminalReadout {n : ℕ} (B : Matrix I I R) :
    Matrix I (Fin (n+1)×I) R :=
  Matrix.of fun i j ↦ if j.1=Fin.last n then B i j.2 else 0

def crossoverRecursionColumn {n : ℕ} (C : Fin (n+1)→Matrix I I R) :
    Fin (n+1)→Matrix I I R :=
  Fin.induction 1 (fun i A ↦ C i.succ*A)

private theorem det_crossoverOpenRecursion {n : ℕ} (C : Fin (n+1)→Matrix I I R) :
    (crossoverOpenRecursion C).det=1 := by
  classical
  have hT : (crossoverOpenRecursion C).BlockTriangular
      (fun i : Fin (n+1)×I ↦ toDual i.1) := by
    intro i j h
    have hv : i.1.val<j.1.val := h
    have he : i≠j := fun hEq ↦ (Nat.ne_of_lt hv) (congrArg (fun x : Fin (n+1)×I ↦ x.1.val) hEq)
    simp [crossoverOpenRecursion,he,show j.1.val+1≠i.1.val by omega]
  rw [hT.det_fintype]
  have hBlock (i : (Fin (n+1))ᵒᵈ) :
      ((crossoverOpenRecursion C).toSquareBlock (fun x ↦ toDual x.1) i)=1 := by
    ext ⟨⟨a,p⟩,ha⟩ ⟨⟨b,q⟩,hb⟩
    have hEq : a=b := congrArg ofDual (ha.trans hb.symm)
    subst b
    change (crossoverOpenRecursion C) (a,p) (a,q)=_
    simp [crossoverOpenRecursion,Matrix.one_apply]
  simp only [hBlock,Matrix.det_one,Finset.prod_const_one]

private theorem crossoverOpenRecursion_mul_column {n : ℕ} (C : Fin (n+1)→Matrix I I R) :
    crossoverOpenRecursion C * (Matrix.of fun i j ↦ crossoverRecursionColumn C i.1 i.2 j)=
      crossoverInitialColumn n := by
  classical
  let V : Matrix (Fin (n+1)×I) I R := Matrix.of fun i j ↦ crossoverRecursionColumn C i.1 i.2 j
  let S : Matrix (Fin (n+1)×I) (Fin (n+1)×I) R :=
    Matrix.of fun i j ↦ if j.1.val+1=i.1.val then C i.1 i.2 j.2 else 0
  change (1-S)*V=crossoverInitialColumn n
  rw [Matrix.sub_mul,Matrix.one_mul]
  ext ⟨i,p⟩ q
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [V,S,Matrix.mul_apply,crossoverRecursionColumn,crossoverInitialColumn]
  · have hEntry (j : Fin n) : (S*V) (j.succ,p) q=(C j.succ*crossoverRecursionColumn C j.castSucc) p q := by
      rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
      calc
        _ = ∑ b : I,S (j.succ,p) (j.castSucc,b)*V (j.castSucc,b) q := by
          apply Finset.sum_eq_single j.castSucc
          · intro a _ ha
            have ha' : a.val≠j.val := fun he ↦ ha (Fin.ext he)
            simp [S,ha']
          · simp
        _ = _ := by simp [S,V]
    rw [Matrix.sub_apply,hEntry]
    simp [V,crossoverRecursionColumn,crossoverInitialColumn]

private theorem det_crossoverCyclicRecursion_aux {n : ℕ} (C : Fin (n+1)→Matrix I I R) :
    (crossoverOpenRecursion C-crossoverInitialColumn n*crossoverTerminalReadout (C 0)).det=
      (1-(C 0)*crossoverRecursionColumn C (Fin.last n)).det := by
  classical
  let T := crossoverOpenRecursion C
  let E : Matrix (Fin (n+1)×I) I R := crossoverInitialColumn n
  let V : Matrix (Fin (n+1)×I) I R := Matrix.of fun i j ↦ crossoverRecursionColumn C i.1 i.2 j
  let B := crossoverTerminalReadout (n:=n) (C 0)
  have hTV : T*V=E := crossoverOpenRecursion_mul_column C
  have hBV : B*V=C 0*crossoverRecursionColumn C (Fin.last n) := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
    calc
      _ = ∑ a : I,B i (Fin.last n,a)*V (Fin.last n,a) j := by
        apply Finset.sum_eq_single (Fin.last n)
        · intro b _ hb
          simp [B,crossoverTerminalReadout,hb]
        · simp
      _ = _ := by simp [B,V,crossoverTerminalReadout]
  have hFactor : T-E*B=T*(1-V*B) := by rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hTV]
  change (T-E*B).det=_
  rw [hFactor,Matrix.det_mul,det_crossoverOpenRecursion C,one_mul,Matrix.det_one_sub_mul_comm,hBV]

def crossoverCyclicRecursion {n : ℕ} (C : Fin (n+1)→Matrix I I R) :
    Matrix (Fin (n+1)×I) (Fin (n+1)×I) R :=
  1-Matrix.of (fun i j ↦ if j.1=(finRotate (n+1)).symm i.1 then C i.1 i.2 j.2 else 0)

theorem det_crossoverCyclicRecursion {n : ℕ} (C : Fin (n+1)→Matrix I I R) :
    (crossoverCyclicRecursion C).det=(1-C 0*crossoverRecursionColumn C (Fin.last n)).det := by
  classical
  have hEq : crossoverCyclicRecursion C =
      crossoverOpenRecursion C-crossoverInitialColumn n*crossoverTerminalReadout (C 0) := by
    ext ⟨i,p⟩ ⟨j,q⟩
    let E : Matrix (Fin (n+1)×I) I R := crossoverInitialColumn n
    let B : Matrix I (Fin (n+1)×I) R := crossoverTerminalReadout (C 0)
    have hEntry : (E*B) (i,p) (j,q) =
        if i=0 ∧ j=Fin.last n then C 0 p q else 0 := by
      by_cases hi : i=0 <;> by_cases hj : j=Fin.last n <;>
        simp [E,B,Matrix.mul_apply,crossoverInitialColumn,crossoverTerminalReadout,hi,hj,Matrix.one_apply]
    have hPrev0 : (finRotate (n+1)).symm 0=Fin.last n :=
      (finRotate (n+1)).symm_apply_eq.mpr (finRotate_last (n:=n)).symm
    change (crossoverCyclicRecursion C) (i,p) (j,q)=(crossoverOpenRecursion C-E*B) (i,p) (j,q)
    rw [Matrix.sub_apply,hEntry]
    by_cases hi : i=0
    · subst i
      simp [crossoverCyclicRecursion,crossoverOpenRecursion,hPrev0,-finRotate_symm_apply]
    · have hPrev : j=(finRotate (n+1)).symm i ↔ j.val+1=i.val := by
        have hp := coe_finRotate_symm_of_ne_zero hi
        have hPos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi)
        constructor
        · intro hj
          rw [hj,hp]
          omega
        · intro hj
          apply Fin.ext
          rw [hp]
          omega
      simp [crossoverCyclicRecursion,crossoverOpenRecursion,hi,hPrev,-finRotate_symm_apply]
  rw [hEq,det_crossoverCyclicRecursion_aux]

end NHBandPoisson
