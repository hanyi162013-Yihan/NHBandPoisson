module

public import NHBandPoisson.CrossoverCenterPositiveRightUnitary
public import NHBandPoisson.CrossoverIndependentEdgeGauge

/-! Site-dependent right-unitary changes of the positive frames
preserve the center gauged edge determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing

namespace NHBandPoisson

private theorem blockDiagonal_sandwich_entry {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (A B : J→Matrix I I ℂ) (E : Matrix (I×J) (I×J) ℂ) (i j : J) (p q : I) :
    (Matrix.blockDiagonal A*E*Matrix.blockDiagonal B) (p,i) (q,j)=
      (A i*(E.submatrix (fun a ↦ (a,i)) (fun b ↦ (b,j)))*B j) p q := by
  have hRow (a b : I) (u v : J) : (Matrix.blockDiagonal A*E) (a,u) (b,v)=
      (A u*(E.submatrix (fun x ↦ (x,u)) (fun y ↦ (y,v)))) a b := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Matrix.blockDiagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Matrix.submatrix_apply]
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hRow]

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "I" => J×(F×F)
local notation "U" => ComplexUnitary F
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

private def centerSpatialEdgeBlock (g h V : J→M) (i j : J) : P :=
  let K (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
  (if i=j then (K (next i)).toBlocks₁₁ ⊗ₖ V i+(K i).toBlocks₂₂ ⊗ₖ (1:M) else 0)+
  (if j=next i then (K (next i)).toBlocks₁₂ ⊗ₖ V i else 0)+
  (if j=prev i then (K i).toBlocks₂₁ ⊗ₖ (1:M) else 0)

private theorem centerSpatialEdgeBlock_apply (g h V : J→M) (i j : J) (p q : F×F) :
    centerSpatialEdgeBlock g h V i j p q=crossoverLocalGaugedEdgeMatrix g h V (i,p) (j,q) := by
  by_cases hn : j=next i
  all_goals
    simp only [centerSpatialEdgeBlock,crossoverLocalGaugedEdgeMatrix,hn,Matrix.add_apply,Matrix.ite_apply,
      Matrix.kroneckerMap_apply,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,
      Matrix.zero_apply,ite_true,ite_false]
  all_goals rfl

set_option maxHeartbeats 9500000 in
private theorem centerSpatialEdgeBlock_right_unitary (g h V : J→M) (u : J→U) (i j : J) :
    let g' (s : J) := (u s).valᴴ*g s*(u (prev s)).val
    let h' (s : J) := (u s).valᴴ*h s*(u (next s)).val
    centerSpatialEdgeBlock g' h' V i j=
      ((u i).valᴴ ⊗ₖ (1:M))*centerSpatialEdgeBlock g h V i j*((u j).val ⊗ₖ (1:M)) := by
  intro g' h'
  let K (s : J) := ginibreLocalSpecialEdgeCovariance (g s) (h s)
  let L (s : J) := ginibreLocalSpecialEdgeCovariance (g' s) (h' s)
  have hL (s : J) : L s=Matrix.fromBlocks
      ((u (prev s)).valᴴ*(K s).toBlocks₁₁*(u (prev s)).val)
      ((u (prev s)).valᴴ*(K s).toBlocks₁₂*(u s).val)
      ((u s).valᴴ*(K s).toBlocks₂₁*(u (prev s)).val)
      ((u s).valᴴ*(K s).toBlocks₂₂*(u s).val) :=
    ginibreLocalSpecialEdgeCovariance_right_unitary (g s) (h s) (u s) (u (prev s)) (u (next s))
  have hSandwich (A B : M) (v w : J) : ((u v).valᴴ ⊗ₖ (1:M))*(A ⊗ₖ B)*((u w).val ⊗ₖ (1:M))=
      ((u v).valᴴ*A*(u w).val) ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  change (if i=j then (L (next i)).toBlocks₁₁ ⊗ₖ V i+(L i).toBlocks₂₂ ⊗ₖ (1:M) else 0)+
    (if j=next i then (L (next i)).toBlocks₁₂ ⊗ₖ V i else 0)+
    (if j=prev i then (L i).toBlocks₂₁ ⊗ₖ (1:M) else 0)=_
  rw [hL (next i),hL i]
  simp only [Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂,Equiv.symm_apply_apply,centerSpatialEdgeBlock,
    Matrix.mul_add,Matrix.add_mul,mul_ite,ite_mul,Matrix.mul_zero,Matrix.zero_mul,hSandwich]
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·+·)
    · split_ifs with hij
      · rw [hij]
      · rfl
    · split_ifs with hj
      · rw [hj]
      · rfl
  · split_ifs with hj
    · rw [hj]
    · rfl

private theorem det_crossoverLocalGaugedAugmented_center_edge (g h V : J→M) :
    (crossoverLocalGaugedAugmented g h (fun _ ↦ 1) V 0).det=(crossoverLocalGaugedEdgeMatrix g h V).det := by
  have h : crossoverLocalGaugedAugmented g h (fun _ ↦ 1) V 0=
      Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 (crossoverLocalGaugedEdgeMatrix g h V) := by
    ext (i|i) (j|j) <;> simp only [crossoverLocalGaugedAugmented,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,zero_mul,star_zero,neg_zero,Matrix.zero_apply]
    simp only [Matrix.one_apply,Prod.ext_iff]
    split_ifs <;> tauto
  rw [h,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]

set_option maxHeartbeats 12500000 in
theorem det_crossoverLocalGaugedAugmented_center_right_unitary (g h V : J→M) (u : J→U) :
    let g' (i : J) := (u i).valᴴ*g i*(u (prev i)).val
    let h' (i : J) := (u i).valᴴ*h i*(u (next i)).val
    (crossoverLocalGaugedAugmented g' h' (fun _ ↦ 1) V 0).det=
      (crossoverLocalGaugedAugmented g h (fun _ ↦ 1) V 0).det := by
  intro g' h'
  rw [det_crossoverLocalGaugedAugmented_center_edge,det_crossoverLocalGaugedAugmented_center_edge]
  let e := Equiv.prodComm (F×F) J
  let E := (crossoverLocalGaugedEdgeMatrix g h V).submatrix e e
  let E' := (crossoverLocalGaugedEdgeMatrix g' h' V).submatrix e e
  let A (i : J) : P := (u i).valᴴ ⊗ₖ (1:M)
  let B (i : J) : P := (u i).val ⊗ₖ (1:M)
  have hBlock (i j : J) : E.submatrix (fun p ↦ (p,i)) (fun q ↦ (q,j))=centerSpatialEdgeBlock g h V i j := by
    ext p q
    exact (centerSpatialEdgeBlock_apply g h V i j p q).symm
  have hEq : E'=Matrix.blockDiagonal A*E*Matrix.blockDiagonal B := by
    ext ⟨p,i⟩ ⟨q,j⟩
    rw [blockDiagonal_sandwich_entry,hBlock]
    have h := congrArg (fun T : P ↦ T p q) (centerSpatialEdgeBlock_right_unitary g h V u i j)
    change crossoverLocalGaugedEdgeMatrix g' h' V (i,p) (j,q)=_
    rw [← centerSpatialEdgeBlock_apply]
    exact h
  have hAB : Matrix.blockDiagonal A*Matrix.blockDiagonal B=1 := by
    rw [← Matrix.blockDiagonal_mul]
    have hP (i : J) : A i*B i=1 := by
      dsimp only [A,B]
      rw [← Matrix.mul_kronecker_mul,complexUnitary_conjTranspose_mul,Matrix.one_mul]
      simp
    simp only [hP]
    exact Matrix.blockDiagonal_one
  have hDet : E'.det=E.det := by
    rw [hEq,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hAB,Matrix.det_one,one_mul]
  simpa only [E,E',Matrix.det_submatrix_equiv_self] using hDet

end NHBandPoisson
