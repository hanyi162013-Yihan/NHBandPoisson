module

public import NHBandPoisson.BlockSchurResolvent
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Complex.Basic

/-! Resolvents of a principal restriction differ from the corresponding
entries of the full resolvent by terms through the cut. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

abbrev RestrictionExterior {I J : Type*} (e : J ↪ I) :=
  {i : I // i ∉ Set.range e}

theorem inverse_submatrix_sub_inverse_eq_cross {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (T : Matrix I I ℂ) (e : J ↪ I) [DecidablePred (· ∈ Set.range e)]
    (hT : T.det ≠ 0) (hD : (T.submatrix e e).det ≠ 0) :
    T⁻¹.submatrix e e - (T.submatrix e e)⁻¹ =
      -((T.submatrix e e)⁻¹ * T.submatrix e (Subtype.val : RestrictionExterior e → I) *
        T⁻¹.submatrix (Subtype.val : RestrictionExterior e → I) e) := by
  classical
  let E : J ⊕ RestrictionExterior e ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun i ↦ i ∈ Set.range e))
  let A := T.submatrix e e
  let G := T⁻¹.submatrix e e
  let B := T.submatrix e (Subtype.val : RestrictionExterior e → I)
  let H := T⁻¹.submatrix (Subtype.val : RestrictionExterior e → I) e
  have hP : (T*T⁻¹).submatrix e e = A*G+B*H := by
    ext i j
    simp only [A,G,B,H,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.add_apply]
    let f (k : I) := T (e i) k * T⁻¹ k (e j)
    calc
      _ = ∑ k : J ⊕ RestrictionExterior e, f (E k) := (Equiv.sum_comp E f).symm
      _ = _ := by rw [Fintype.sum_sum_type]; rfl
  have hI : (1 : Matrix I I ℂ).submatrix e e = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.one_apply,e.injective.eq_iff]
  rw [Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT),hI] at hP
  have h := congrArg (A⁻¹*·) hP
  have hA : A⁻¹*A=1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hD)
  rw [mul_one,Matrix.mul_add,← Matrix.mul_assoc A⁻¹ A G,hA,one_mul,← Matrix.mul_assoc A⁻¹ B H] at h
  change G-A⁻¹=-(A⁻¹*B*H)
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm,← sub_eq_add_neg]; exact eq_sub_iff_add_eq.mpr h.symm)

theorem inverse_submatrix_sub_inverse_eq_cross' {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (T : Matrix I I ℂ) (e : J ↪ I) [DecidablePred (· ∈ Set.range e)]
    (hT : T.det ≠ 0) (hD : (T.submatrix e e).det ≠ 0) :
    T⁻¹.submatrix e e - (T.submatrix e e)⁻¹ =
      -(T⁻¹.submatrix e (Subtype.val : RestrictionExterior e → I) *
        T.submatrix (Subtype.val : RestrictionExterior e → I) e * (T.submatrix e e)⁻¹) := by
  classical
  have h := inverse_submatrix_sub_inverse_eq_cross Tᵀ e (by rwa [Matrix.det_transpose])
    (by rw [← Matrix.transpose_submatrix,Matrix.det_transpose]; exact hD)
  have h' := congrArg Matrix.transpose h
  simp only [← Matrix.transpose_nonsing_inv,← Matrix.transpose_submatrix] at h'
  simp only [Matrix.transpose_sub,Matrix.transpose_neg,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mul_assoc] at h' ⊢
  exact h'

theorem inverse_submatrix_apply_sub_inverse_eq_sum {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (T : Matrix I I ℂ) (e : J ↪ I) [DecidablePred (· ∈ Set.range e)]
    (hT : T.det ≠ 0) (hD : (T.submatrix e e).det ≠ 0)
    (x y : J) :
    T⁻¹ (e x) (e y) - (T.submatrix e e)⁻¹ x y =
      -(∑ u : J, ∑ v : RestrictionExterior e, (T.submatrix e e)⁻¹ x u * T (e u) v.val *
        T⁻¹ v.val (e y)) := by
  classical
  have h := congrArg (fun M : Matrix J J ℂ ↦ M x y) (inverse_submatrix_sub_inverse_eq_cross T e hT hD)
  rw [Matrix.mul_assoc] at h
  simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.submatrix_apply] at h
  rw [h]
  congr 1
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Matrix.mul_apply, Matrix.submatrix_apply,Finset.mul_sum,mul_assoc]

end NHBandPoisson
