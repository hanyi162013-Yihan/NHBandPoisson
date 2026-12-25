module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Entry bounds for the finite-rank inverse correction in the bordered
Schur determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem norm_mul_apply_le_rowSum {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) {b : ℝ} (hB : ∀ j k,‖B j k‖≤b)
    (i : I) (k : K) : ‖(A*B) i k‖≤(∑ j,‖A i j‖)*b := by
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB j k) (norm_nonneg _)

private theorem norm_mul_apply_le_columnSum {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) {a : ℝ} (hA : ∀ i j,‖A i j‖≤a)
    (i : I) (k : K) : ‖(A*B) i k‖≤a*(∑ j,‖B j k‖) := by
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Woodbury correction with entry control in terms of the inverse row
and column sums and the entries of the two border frames. -/
theorem exists_crossover_border_inverse_correction {J : Type*} [Fintype J] [DecidableEq J]
    {r : ℕ} (D : Matrix J J ℂ) (U : Matrix J (Fin r) ℂ) (V : Matrix (Fin r) J ℂ)
    (hD : IsUnit D) (hE : IsUnit (1+V*D⁻¹*U))
    {R C u v e : ℝ} (hC : 0≤C) (hu : 0≤u) (hv : 0≤v) (he : 0≤e)
    (hRow : ∀ i, (∑ j,‖D⁻¹ i j‖)≤R) (hCol : ∀ j, (∑ i,‖D⁻¹ i j‖)≤C)
    (hU : ∀ i j,‖U i j‖≤u) (hV : ∀ i j,‖V i j‖≤v)
    (hInv : ∀ i j,‖((1+V*D⁻¹*U : Matrix (Fin r) (Fin r) ℂ)⁻¹) i j‖≤e) :
    ∃ X : Matrix J (Fin r) ℂ, ∃ Y : Matrix (Fin r) J ℂ,
      (D+U*V)⁻¹=D⁻¹+X*Y ∧
      ∀ i j,‖(X*Y) i j‖≤(r:ℝ)^2*R*C*u*v*e := by
  let E := (1+V*D⁻¹*U)⁻¹
  let A := D⁻¹*U
  let X := -(A*E)
  let Y := V*D⁻¹
  have hA (i : J) (j : Fin r) : ‖A i j‖≤R*u :=
    (norm_mul_apply_le_rowSum D⁻¹ U hU i j).trans (mul_le_mul_of_nonneg_right (hRow i) hu)
  have hX (i : J) (j : Fin r) : ‖X i j‖≤((r:ℝ)*(R*u))*e := by
    change ‖-(A*E) i j‖≤_
    rw [norm_neg]
    refine (norm_mul_apply_le_rowSum A E hInv i j).trans ?_
    apply mul_le_mul_of_nonneg_right _ he
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun k _ ↦ hA i k))
  have hY (i : Fin r) (j : J) : ‖Y i j‖≤v*C :=
    (norm_mul_apply_le_columnSum V D⁻¹ hV i j).trans (mul_le_mul_of_nonneg_left (hCol j) hv)
  refine ⟨X,Y,?_,?_⟩
  · have hE' : IsUnit ((1 : Matrix (Fin r) (Fin r) ℂ)⁻¹+V*D⁻¹*U) := by simpa using hE
    have h := Matrix.add_mul_mul_inv_eq_sub D U (1 : Matrix (Fin r) (Fin r) ℂ) V hD isUnit_one hE'
    have hOne : (1 : Matrix (Fin r) (Fin r) ℂ)⁻¹=1 := by simp
    simp only [Matrix.mul_one,hOne] at h
    rw [h]
    simp only [X,Y,A,E,Matrix.neg_mul,sub_eq_add_neg,Matrix.mul_assoc]
  · intro i j
    refine (norm_mul_apply_le_rowSum X Y hY i j).trans ?_
    have hRowX : (∑ k,‖X i k‖)≤(r:ℝ)*(((r:ℝ)*(R*u))*e) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (Finset.sum_le_sum (s:=Finset.univ) (fun k _ ↦ hX i k))
    calc
      _ ≤ ((r:ℝ)*(((r:ℝ)*(R*u))*e))*(v*C) :=
        mul_le_mul_of_nonneg_right hRowX (mul_nonneg hv hC)
      _ = _ := by ring

end NHBandPoisson
