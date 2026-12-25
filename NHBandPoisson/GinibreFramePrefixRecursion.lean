module

public import NHBandPoisson.GinibreFrameClosingRow

/-! The bordered triangular recursion holds for every partial product,
and the inverse has the same explicit lower-block representation. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "U" => Mˣ
local notation "V" => (I → ℂ)
local notation "J" => I ⊕ Fin 1
local notation "X" => HermitianMatrixCoordinates k

theorem ginibreFrameRow_ordered_prefix (B : Fin n → U) (d : Fin n → ℝ) (η : Fin n → V) (i : Fin n) :
    (List.ofFn (ginibreFramePrefix (fun j ↦ ginibreFrameRow (B j) (d j) (η j)) i)).prod =
      ginibreFrameRow (List.ofFn (ginibreFramePrefix B i)).prod (∑ j, ginibreFramePrefix d i j)
        (∑ j, ginibreFramePrefix (fun a ↦ η a ᵥ* ginibreFrameRowPrefixWeight B d a) i j) := by
  exact ginibreFrameRow_ordered_product (ginibreFramePrefix B i) (ginibreFramePrefix d i)
    (ginibreFramePrefix η i)

theorem ginibreFrameRow_inverse (B : U) (d : ℝ) (η : V) :
    (ginibreFrameRow B d η)⁻¹ =
      ginibreFrameRow B⁻¹ (-d) (-((Real.exp (-d):ℂ) • (η ᵥ* B.val))) := by
  apply Matrix.inv_eq_right_inv
  rw [ginibreFrameRow_mul]
  have hc : (-(Real.exp (-d):ℂ) • (η ᵥ* B.val)) ᵥ* (B⁻¹:U).val =
      -(Real.exp (-d):ℂ) • η := by
    rw [smul_vecMul,vecMul_vecMul]
    simp only [Units.mul_inv,vecMul_one]
  have he : (Real.exp d:ℂ) * -(Real.exp (-d):ℂ) = -(1:ℂ) := by
    rw [mul_neg,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  simp only [← neg_smul,hc,smul_smul,he,neg_one_smul,add_neg_cancel,mul_inv_cancel]
  exact ginibreFrameRow_one

def ginibreFrameTriangularPrefix {rank sites : ℕ}
    (y : Fin sites → HermitianMatrixCoordinates rank) (i : Fin sites) :
    (Matrix (Fin rank) (Fin rank) ℂ)ˣ :=
  (List.ofFn (ginibreFramePrefix (fun j ↦ ginibreFrameTriangularUnit (y j)) i)).prod

set_option maxHeartbeats 3800000 in
theorem ginibreFrameExtendClosedRow_prefix (a : Fin n → ℝ) (x : Fin n → X)
    (z : Fin n → V) (i : Fin (n+1)) :
    let e : J ≃ Fin (k+1) := finSumFinEquiv
    let H := ginibreFrameTriangularPrefix (ginibreFrameCloseCoordinates x) i
    let d := ginibreFrameClosingRowLogDiagonal a
    let E := ginibreFrameClosingRowWeight a x
    let η : Fin (n+1) → V := Fin.snoc (α:=fun _ ↦ V) (fun j ↦ star (z j)) (-∑ j, star (z j))
    let c := ginibreFrameRowMeanShift E η
    (ginibreFrameTriangularPrefix (ginibreFrameExtendClosedRow a x z) i).val.submatrix e e =
      ginibreFrameRow H (∑ j, ginibreFramePrefix d i j)
        (∑ j, ginibreFramePrefix (fun t ↦ (η t+c) ᵥ* E t) i j) := by
  intro e H d E η c
  let R := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let y := ginibreFrameExtendClosedRow a x z
  let B (j : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x j)
  let g (j : Fin (n+1)) := ginibreFrameTriangularUnit (y j)
  have hSite (j : Fin (n+1)) : R (g j).val = ginibreFrameRow (B j) (d j) (η j+c) := by
    have h := ginibreFrameTriangular_splitLast (2*d j) (star (η j+c)) (ginibreFrameCloseCoordinates x j)
    change (ginibreFrameTriangular (y j)).submatrix e e=_ at h
    change (ginibreFrameTriangular (y j)).submatrix e e=_
    rw [h]
    unfold ginibreFrameRow
    simp only [B,ginibreFrameTriangularUnit_val,star_star,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    congr 1
    ext l m
    have hm : l=m := Subsingleton.elim _ _
    subst m
    simp
  let Q := Units.coeHom (Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
  change R (Q (List.ofFn (ginibreFramePrefix g i)).prod)=_
  rw [map_list_prod Q,map_list_prod R,List.map_map,List.map_ofFn]
  have hEq : ((R ∘ Q) ∘ ginibreFramePrefix g i) =
      ginibreFramePrefix (fun j ↦ ginibreFrameRow (B j) (d j) (η j+c)) i := by
    funext j
    exact hSite _
  rw [hEq,ginibreFrameRow_ordered_prefix]
  rfl

end NHBandPoisson
