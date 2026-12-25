module

public import NHBandPoisson.GinibreOrbitalDeterminantBox
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Taking adjacent row differences reduces a matrix with constant final column to its corner. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "M" => Matrix I I ℝ

def ginibreAdjacentDifferenceMatrix (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  1 - Matrix.of (fun i j : Fin (n+1) ↦ if i.val+1=j.val then 1 else 0)

theorem det_ginibreAdjacentDifferenceMatrix (n : ℕ) :
    (ginibreAdjacentDifferenceMatrix n).det=1 := by
  have h : (ginibreAdjacentDifferenceMatrix n).IsUpperTriangular := by
    intro i j h
    have hij : i≠j := ne_of_gt h
    have hn : i.val+1≠j.val := by
      change j.val < i.val at h
      omega
    simp [ginibreAdjacentDifferenceMatrix,hn,hij]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [ginibreAdjacentDifferenceMatrix]

theorem ginibreAdjacentDifferenceMatrix_mul_castSucc (A : M) (i : Fin n) (j : I) :
    (ginibreAdjacentDifferenceMatrix n*A) i.castSucc j = A i.castSucc j-A i.succ j := by
  have hR : ginibreAdjacentDifferenceMatrix n i.castSucc =
      Pi.single i.castSucc 1-Pi.single i.succ 1 := by
    funext k
    have h : k.val=i.val+1 ↔ k=i.succ := by
      constructor
      · exact fun hk ↦ Fin.ext hk
      · rintro rfl
        rfl
    simp [ginibreAdjacentDifferenceMatrix,Matrix.one_apply,Pi.single_apply,eq_comm,h]
  change (ginibreAdjacentDifferenceMatrix n i.castSucc) ⬝ᵥ (fun k ↦ A k j)=_
  rw [hR,sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

theorem ginibreAdjacentDifferenceMatrix_mul_last (A : M) (j : I) :
    (ginibreAdjacentDifferenceMatrix n*A) (Fin.last n) j=A (Fin.last n) j := by
  have hR : ginibreAdjacentDifferenceMatrix n (Fin.last n) = Pi.single (Fin.last n) 1 := by
    funext k
    have h : k.val≠n+1 := k.isLt.ne
    simp [ginibreAdjacentDifferenceMatrix,Matrix.one_apply,Pi.single_apply,eq_comm,h]
  change (ginibreAdjacentDifferenceMatrix n (Fin.last n)) ⬝ᵥ (fun k ↦ A k j)=_
  rw [hR,single_dotProduct,one_mul]

theorem det_ginibreAdjacentRows (A : M) (hA : ∀ i, A i (Fin.last n)=1) :
    A.det = (Matrix.of fun i j : Fin n ↦ A i.castSucc j.castSucc-A i.succ j.castSucc).det := by
  let C := ginibreAdjacentDifferenceMatrix n*A
  let e : Fin n ⊕ Fin 1 ≃ I := finSumFinEquiv
  let B := C.submatrix e e
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ A i.castSucc j.castSucc-A i.succ j.castSucc
  have hB : B=Matrix.fromBlocks D 0 B.toBlocks₂₁ 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change C i.castSucc j.castSucc=_
      exact ginibreAdjacentDifferenceMatrix_mul_castSucc A i j.castSucc
    · have hj : j=0 := Subsingleton.elim _ _
      subst j
      change (ginibreAdjacentDifferenceMatrix n*A) i.castSucc (Fin.last n)=0
      rw [ginibreAdjacentDifferenceMatrix_mul_castSucc,hA,hA,sub_self]
    · rfl
    · have hi : i=0 := Subsingleton.elim _ _
      have hj : j=0 := Subsingleton.elim _ _
      subst i j
      change (ginibreAdjacentDifferenceMatrix n*A) (Fin.last n) (Fin.last n) = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      rw [ginibreAdjacentDifferenceMatrix_mul_last,hA,Matrix.one_apply_eq]
  calc
    _ = C.det := by rw [Matrix.det_mul,det_ginibreAdjacentDifferenceMatrix,one_mul]
    _ = B.det := (Matrix.det_submatrix_equiv_self e C).symm
    _ = _ := by rw [hB,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]

end NHBandPoisson
