module

public import NHBandPoisson.GinibreSimplexLogCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The normalized exponentials have the simplex Jacobian given by the product of all shares. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)
local notation "L" => (V →L[ℝ] ℝ)

def ginibreSimplexExpTotalDifferential (x : V) : L :=
  ∑ j : Fin n, Real.exp (x j) • (ContinuousLinearMap.proj j : L)

def ginibreSimplexExpDifferential (x : V) : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i : Fin n ↦
    Real.exp (x i) • (-(ginibreSimplexExpTotal x ^ 2)⁻¹ • ginibreSimplexExpTotalDifferential x) +
    (ginibreSimplexExpTotal x)⁻¹ • (Real.exp (x i) • (ContinuousLinearMap.proj i : L))

theorem hasFDerivAt_ginibreSimplexExpChart (x : V) :
    HasFDerivAt ginibreSimplexExpChart (ginibreSimplexExpDifferential x) x := by
  have hE (i : Fin n) : HasFDerivAt (fun y : V ↦ Real.exp (y i))
      (Real.exp (x i) • (ContinuousLinearMap.proj i : L)) x :=
    (ContinuousLinearMap.proj i : L).hasFDerivAt.exp
  have hT : HasFDerivAt ginibreSimplexExpTotal (ginibreSimplexExpTotalDifferential x) x := by
    have h := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ ↦ hE i)).const_add 1
    exact h
  have hI := (hasDerivAt_inv (ginibreSimplexExpTotal_pos x).ne').comp_hasFDerivAt x hT
  unfold ginibreSimplexExpChart ginibreSimplexExpDifferential
  apply hasFDerivAt_pi.mpr
  intro i
  simpa only [div_eq_mul_inv,Function.comp_apply] using (hE i).fun_mul hI

theorem toMatrix_ginibreSimplexExpDifferential (x : V) :
    LinearMap.toMatrix' (ginibreSimplexExpDifferential x).toLinearMap =
      Matrix.diagonal (ginibreSimplexExpChart x) *
        (1 + Matrix.replicateCol Unit (fun _ ↦ (-1 : ℝ)) *
          Matrix.replicateRow Unit (ginibreSimplexExpChart x)) := by
  classical
  ext i j
  rw [LinearMap.toMatrix'_apply,Matrix.diagonal_mul]
  change ginibreSimplexExpDifferential x (Pi.single j 1) i = _
  simp only [ginibreSimplexExpDifferential,ginibreSimplexExpTotalDifferential,
    ContinuousLinearMap.pi_apply,_root_.add_apply,_root_.smul_apply,_root_.sum_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,
    Fintype.sum_unique,Matrix.replicateCol_apply,Matrix.replicateRow_apply,neg_one_mul]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,Matrix.one_apply]
    simp only [ginibreSimplexExpChart,Pi.single_apply]
    have h := (ginibreSimplexExpTotal_pos x).ne'
    field_simp [h]
    ring
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,mul_zero]
  · simp

theorem det_ginibreSimplexExpDifferential (x : V) :
    (ginibreSimplexExpDifferential x).det =
      Real.exp (∑ i, x i)*(ginibreSimplexExpTotal x)⁻¹^(n+1) := by
  change (ginibreSimplexExpDifferential x).toLinearMap.det=_
  rw [← LinearMap.det_toMatrix',toMatrix_ginibreSimplexExpDifferential,Matrix.det_mul,
    Matrix.det_diagonal,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have h : 1 + ginibreSimplexExpChart x ⬝ᵥ (fun _ ↦ -1) =
      (ginibreSimplexExpTotal x)⁻¹ := by
    simp only [dotProduct,mul_neg, mul_one, Finset.sum_neg_distrib,← sub_eq_add_neg]
    exact one_sub_sum_ginibreSimplexExpChart x
  rw [h]
  simp only [ginibreSimplexExpChart,div_eq_mul_inv,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_sum,pow_succ,mul_assoc]

end NHBandPoisson
