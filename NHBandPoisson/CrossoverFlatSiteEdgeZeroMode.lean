module

public import NHBandPoisson.GinibreFlatShiftedTrace

/-! The constant spatial mode of the flat inverse is diagonal in the
site and edge components. These are the row sums that enter the
Hilbert–Schmidt limit of the transported causal kernel. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J⊕J
local notation "M" => Matrix J J ℂ

private theorem ginibreForwardShiftComplex_rows (i : J) :
    (∑ j,ginibreForwardShiftComplex (l+1) i j)=1 := by
  rw [show (∑ j,ginibreForwardShiftComplex (l+1) i j)=((ginibreForwardShiftComplex (l+1))*ᵥ(fun _ : J ↦ (1:ℂ))) i by
    simp only [Matrix.mulVec,dotProduct,mul_one]]
  rw [ginibreForwardShiftComplex,Matrix.permMatrix_mulVec]
  rfl

private theorem ginibreForwardShiftComplex_transpose_rows (i : J) :
    (∑ j,(ginibreForwardShiftComplex (l+1)).transpose i j)=1 := by
  rw [show (∑ j,(ginibreForwardShiftComplex (l+1)).transpose i j)=
      ((ginibreForwardShiftComplex (l+1)).transpose*ᵥ(fun _ : J ↦ (1:ℂ))) i by
    simp only [Matrix.mulVec,dotProduct,mul_one]]
  rw [ginibreForwardShiftComplex,Matrix.transpose_permMatrix,Matrix.permMatrix_mulVec]
  rfl

private theorem ginibreFlatEdgeTheta_rows (i : J) :
    (∑ j,ginibreFlatEdgeTheta (l+1) i j)=0 := by
  simp only [ginibreFlatEdgeTheta,Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul,
    ← Finset.mul_sum,Finset.sum_sub_distrib,ginibreForwardShiftComplex_transpose_rows]
  simp [Matrix.one_apply]

private theorem ginibreFlatEdgeTheta_conjTranspose_rows (i : J) :
    (∑ j,(ginibreFlatEdgeTheta (l+1))ᴴ i j)=0 := by
  have h : (ginibreForwardShiftComplex (l+1)).transposeᴴ=ginibreForwardShiftComplex (l+1) := by
    rw [ginibreForwardShiftComplex,Matrix.transpose_permMatrix,Matrix.conjTranspose_permMatrix,inv_inv]
  rw [ginibreFlatEdgeTheta,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,h]
  simp only [Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul,star_trivial,
    ← Finset.mul_sum,Finset.sum_sub_distrib,ginibreForwardShiftComplex_rows]
  simp [Matrix.one_apply]

private theorem ginibreFlatEdgeKernel_rows (i : J) :
    (∑ j,ginibreFlatEdgeKernel (l+1) i j)=(2/3:ℂ) := by
  simp only [ginibreFlatEdgeKernel,ginibreCycleAveragingComplex,Matrix.smul_apply,Matrix.add_apply,
    Complex.real_smul,smul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib,
    ginibreForwardShiftComplex_rows,ginibreForwardShiftComplex_transpose_rows]
  norm_num [Matrix.one_apply]

theorem ginibreFlatAugmentedSiteEdge_inverse_row_sum (a : ℂ) {δ : ℝ}
    (hδ : 0<δ) (ha : δ≤1-‖a‖^2) (s t : Bool) (i : J) :
    (∑ j : J,(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
      (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j))=
      if s=t then (if s then ((1-‖a‖^2:ℝ):ℂ)⁻¹ else (3/2:ℂ)) else 0 := by
  let r := ((1-‖a‖^2:ℝ):ℂ)
  let b (s : Bool) : ℂ := if s then r else 2/3
  let v (t : Bool) (p : S) : ℂ := p.elim (fun _ ↦ if t then 1 else 0) (fun _ ↦ if t then 0 else 1)
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hr : r≠0 := Complex.ofReal_ne_zero.mpr (hδ.trans_le ha).ne'
  have hE (t : Bool) : G *ᵥ v t = b t • v t := by
    funext p
    rcases p with (i|i) <;> cases t <;>
      simp [v,b,G,r,ginibreFlatAugmentedSiteEdge,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
        ginibreFlatEdgeTheta_rows,ginibreFlatEdgeKernel_rows,← Finset.mul_sum,Matrix.one_apply]
    have h := ginibreFlatEdgeTheta_conjTranspose_rows i
    exact Or.inr h
  have hInv (t : Bool) : G⁻¹ *ᵥ v t = (b t)⁻¹ • v t := by
    have hb : b t≠0 := by cases t <;> simp [b,hr]
    have h := congrArg (G⁻¹ *ᵥ ·) (hE t)
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul G hG,Matrix.one_mulVec,Matrix.mulVec_smul] at h
    calc
      _ = 1 • (G⁻¹*ᵥv t) := (one_smul _ _).symm
      _ = (b t)⁻¹ • (b t • (G⁻¹*ᵥv t)) := by simp only [smul_smul,inv_mul_cancel₀ hb,one_smul]
      _ = _ := congrArg ((b t)⁻¹ • ·) h.symm
  have h := congrFun (hInv t) (ginibreSiteEdgeLabel s i)
  cases s <;> cases t <;>
    simp [v,b,ginibreSiteEdgeLabel,Matrix.mulVec,dotProduct,Fintype.sum_sum_type] at h ⊢ <;>
    first | exact h | simpa [r,G,show (2/3:ℂ)⁻¹=(3/2:ℂ) by norm_num] using h

end NHBandPoisson
