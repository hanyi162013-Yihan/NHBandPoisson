module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Off-diagonal source minors split into the two causal minors. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem norm_det_submatrix_equiv_equiv_complex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix J J ℂ) (r c : I≃J) :
    ‖(A.submatrix r c).det‖=‖A.det‖ := by
  let σ : Equiv.Perm I := c.trans r.symm
  have h : A.submatrix r c=(A.submatrix r r).submatrix id σ := by
    ext i j
    change A (r i) (c j)=A (r i) (r (r.symm (c j)))
    rw [r.apply_symm_apply]
  have hSign : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h,Matrix.det_permute',Matrix.det_submatrix_equiv_self,norm_mul,hSign,one_mul]

private theorem exists_equiv_of_det_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) {P Q : I → Prop}
    (hL : ∀ i j,P i → ¬Q j → A i j=0) (hR : ∀ i j,¬P i → Q j → A i j=0)
    (hA : A.det≠0) :
    ∃ σ : Equiv.Perm I, ∀ i,P i↔Q (σ i) := by
  classical
  have hNonzero : ∃ σ : Equiv.Perm I, (∏ i,A (σ i) i)≠0 := by
    by_contra! h
    apply hA
    rw [Matrix.det_apply']
    simp only [h,mul_zero,Finset.sum_const_zero]
  obtain ⟨σ,hσ⟩ := hNonzero
  have hEntry (i : I) : A (σ i) i≠0 := by
    intro hz
    exact hσ (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  refine ⟨σ.symm,fun i ↦ ?_⟩
  have h := hEntry (σ.symm i)
  rw [σ.apply_symm_apply] at h
  exact ⟨fun hi ↦ not_not.mp (fun hj ↦ h (hL i _ hi hj)),
    fun hj ↦ not_not.mp (fun hi ↦ h (hR i _ hi hj))⟩

set_option maxHeartbeats 1300000 in
/-- A nonzero minor with entries only between opposite sides has
matching row and column counts on the two allowed blocks. Its absolute
determinant is the product for any enumeration of those blocks. -/
theorem norm_det_eq_mul_of_offDiagonal {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (P Q : I → Prop) [DecidablePred P] [DecidablePred Q]
    (hL : ∀ i j,P i → ¬Q j → A i j=0) (hR : ∀ i j,¬P i → Q j → A i j=0)
    (hA : A.det≠0) :
    Nonempty ({i // P i}≃{j // Q j}) ∧
    Nonempty ({i // ¬P i}≃{j // ¬Q j}) ∧
    ∀ (e : {i // P i}≃{j // Q j}) (f : {i // ¬P i}≃{j // ¬Q j}),
      ‖A.det‖ =
        ‖(A.submatrix (Subtype.val : {i // P i}→I) (fun j ↦ (e j).val)).det‖*
        ‖(A.submatrix (Subtype.val : {i // ¬P i}→I) (fun j ↦ (f j).val)).det‖ := by
  obtain ⟨σ,hσ⟩ := exists_equiv_of_det_ne_zero A hL hR hA
  refine ⟨⟨σ.subtypeEquiv hσ⟩,⟨σ.subtypeEquiv (fun i ↦ not_congr (hσ i))⟩,?_⟩
  intro e f
  let r := Equiv.sumCompl P
  let c := (Equiv.sumCongr e f).trans (Equiv.sumCompl Q)
  let B := A.submatrix (Subtype.val : {i // P i}→I) (fun j ↦ (e j).val)
  let D := A.submatrix (Subtype.val : {i // ¬P i}→I) (fun j ↦ (f j).val)
  have hBlock : A.submatrix r c=Matrix.fromBlocks B 0 0 D := by
    ext (i|i) (j|j)
    · rfl
    · exact hL i.val (f j).val i.property (f j).property
    · exact hR i.val (e j).val i.property (e j).property
    · rfl
  calc
    _ = ‖(A.submatrix r c).det‖ := (norm_det_submatrix_equiv_equiv_complex A r c).symm
    _ = _ := by rw [hBlock,Matrix.det_fromBlocks_zero₂₁,norm_mul]

end NHBandPoisson
