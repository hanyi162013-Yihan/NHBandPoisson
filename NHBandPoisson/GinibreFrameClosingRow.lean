module

public import NHBandPoisson.GinibreFrameClosingRowWeights

/-! Extending a closed leading block by the shifted next row gives the exact closed product. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "M" => Matrix I I ℂ
local notation "V" => (I → ℂ)
local notation "X" => HermitianMatrixCoordinates k
local notation "Y" => HermitianMatrixCoordinates (k+1)

theorem eq_ginibreFrameCloseCoordinates_of_free_product {rank : ℕ}
    (x : Fin n → HermitianMatrixCoordinates rank) (y : J → HermitianMatrixCoordinates rank)
    (hFree : ∀ i : Fin n, y i.castSucc=x i)
    (hProd : (List.ofFn (fun i ↦ ginibreFrameTriangularUnit (y i))).prod=1) :
    y=ginibreFrameCloseCoordinates x := by
  let g := ginibreFrameTriangularUnit (k:=rank)
  let w := ginibreFrameCloseCoordinates x
  let G := (List.ofFn (fun i ↦ g (x i))).prod
  have hw (i : Fin n) : w i.castSucc=x i := by
    unfold w ginibreFrameCloseCoordinates
    rw [Fin.snoc_castSucc]
  have hL (z : J → HermitianMatrixCoordinates rank) (hz : ∀ i : Fin n, z i.castSucc=x i) :
      (List.ofFn (fun i ↦ g (z i))).prod=G*g (z (Fin.last n)) := by
    rw [List.ofFn_succ',List.prod_concat]
    simp only [hz,G]
  have hy : G*g (y (Fin.last n))=1 := (hL y hFree).symm.trans hProd
  have hw' : G*g (w (Fin.last n))=1 := (hL w hw).symm.trans (ginibreFrameCloseCoordinates_product_eq_one x)
  funext i
  refine Fin.lastCases ?_ (fun j ↦ (hFree j).trans (hw j).symm) i
  apply injective_ginibreFrameTriangular
  exact congrArg Units.val (mul_left_cancel (hy.trans hw'.symm))

def ginibreFrameExtendClosedRow (a : Fin n → ℝ) (x : Fin n → X) (z : Fin n → V) : J → Y :=
  let E := ginibreFrameClosingRowWeight a x
  let d := ginibreFrameClosingRowLogDiagonal a
  let η : J → V := Fin.snoc (α:=fun _ ↦ V) (fun i ↦ star (z i)) (-∑ i, star (z i))
  let c := ginibreFrameRowMeanShift E η
  fun j ↦ (hermitianLastCoordinateSplitEquiv k).symm
    (2*d j,(star (η j+c),ginibreFrameCloseCoordinates x j))

theorem ginibreFrameExtendClosedRow_castSucc (a : Fin n → ℝ) (x : Fin n → X) (z : Fin n → V)
    (i : Fin n) :
    ginibreFrameExtendClosedRow a x z i.castSucc =
      (hermitianLastCoordinateSplitEquiv k).symm (a i,(ginibreFrameClosingUpperRowShift a x z i,x i)) := by
  have hd : 2*ginibreFrameClosingRowLogDiagonal a i.castSucc=a i := by
    unfold ginibreFrameClosingRowLogDiagonal
    rw [Fin.snoc_castSucc]
    ring
  unfold ginibreFrameExtendClosedRow ginibreFrameClosingUpperRowShift ginibreFrameConjugateRow
  rw [ginibreFrameFreeRowShift_apply,hd,Fin.snoc_castSucc]
  simp only [ginibreFrameCloseCoordinates,Fin.snoc_castSucc]

theorem ginibreFrameExtendClosedRow_product_eq_one (a : Fin n → ℝ) (x : Fin n → X) (z : Fin n → V) :
    (List.ofFn (fun j ↦ ginibreFrameTriangularUnit (ginibreFrameExtendClosedRow a x z j))).prod=1 := by
  let e : I ⊕ Fin 1 ≃ Fin (k+1) := finSumFinEquiv
  let B (j : J) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x j)
  let d := ginibreFrameClosingRowLogDiagonal a
  let η : J → V := Fin.snoc (α:=fun _ ↦ V) (fun i ↦ star (z i)) (-∑ i, star (z i))
  let E := ginibreFrameClosingRowWeight a x
  let c := ginibreFrameRowMeanShift E η
  let R := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let g (j : J) := ginibreFrameTriangularUnit (ginibreFrameExtendClosedRow a x z j)
  have hB : (List.ofFn B).prod=1 := ginibreFrameCloseCoordinates_product_eq_one x
  have hd : (∑ j, d j)=0 := by
    unfold d ginibreFrameClosingRowLogDiagonal
    rw [Fin.sum_univ_castSucc,Fin.snoc_last]
    simp only [Fin.snoc_castSucc,add_neg_cancel]
  have hE : IsUnit (∑ j, E j).det := isUnit_det_sum_ginibreFrameClosingRowWeight a x
  have hP : (List.ofFn (fun j ↦ ginibreFrameRow (B j) (d j) (η j+c))).prod=1 := by
    rw [ginibreFrameRow_ordered_product_eq_one_iff]
    exact ⟨hB,hd,ginibreFrameRowMeanShift_closes E η hE⟩
  have he (j : J) : R (g j).val=ginibreFrameRow (B j) (d j) (η j+c) := by
    have h := ginibreFrameTriangular_splitLast (2*d j) (star (η j+c)) (ginibreFrameCloseCoordinates x j)
    change (ginibreFrameTriangular (ginibreFrameExtendClosedRow a x z j)).submatrix e e=_
      at h
    change (ginibreFrameTriangular (ginibreFrameExtendClosedRow a x z j)).submatrix e e=_
    rw [h]
    unfold ginibreFrameRow
    simp only [B,ginibreFrameTriangularUnit_val,star_star,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    congr 1
    ext i m
    have hm : i=m := Subsingleton.elim _ _
    subst m
    simp
  apply Units.ext
  change ((List.ofFn g).prod).val=1
  apply R.injective
  have hMap : R ((List.ofFn g).prod).val=(List.ofFn (fun j ↦ R (g j).val)).prod := by
    let U := Units.coeHom (Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    change R (U (List.ofFn g).prod) = _
    rw [map_list_prod U,map_list_prod R,List.map_map,List.map_ofFn]
    rfl
  rw [hMap,map_one,funext he,hP]

theorem ginibreFrameExtendClosedRow_eq_close (a : Fin n → ℝ) (x : Fin n → X) (z : Fin n → V) :
    ginibreFrameExtendClosedRow a x z =
      ginibreFrameCloseCoordinates (fun i ↦ (hermitianLastCoordinateSplitEquiv k).symm
        (a i,(ginibreFrameClosingUpperRowShift a x z i,x i))) :=
  eq_ginibreFrameCloseCoordinates_of_free_product _
    (ginibreFrameExtendClosedRow a x z) (ginibreFrameExtendClosedRow_castSucc a x z)
    (ginibreFrameExtendClosedRow_product_eq_one a x z)

end NHBandPoisson
