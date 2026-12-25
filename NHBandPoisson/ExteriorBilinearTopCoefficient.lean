module

public import NHBandPoisson.ExteriorGaussianSigns
public import NHBandPoisson.CommutingSquareZeroPowers
public import NHBandPoisson.ExteriorMatrixDeterminant
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.OfFn

/-! The highest coefficient of a bilinear exterior exponential. -/

@[expose] public noncomputable section

open ExteriorAlgebra Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem exteriorGenerator_mul_list (a : V) (xs : List V) :
    ι ℂ a * (xs.map (ι ℂ)).prod = (-1:ℂ)^xs.length • ((xs.map (ι ℂ)).prod * ι ℂ a) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    rw [← mul_assoc,exteriorGenerator_swap a x,neg_mul,mul_assoc,ih,Algebra.mul_smul_comm,
      mul_neg,mul_one,neg_smul,← mul_assoc]

def exteriorBilinearRowProduct {n : ℕ} (x y : Fin n → V) : ExteriorAlgebra ℂ V :=
  (List.ofFn (fun i ↦ ι ℂ (x i)*ι ℂ (y i))).prod

theorem exteriorBilinearRowProduct_separate {n : ℕ} (x y : Fin n → V) :
    exteriorBilinearRowProduct x y =
      (-1:ℂ)^(∑ i ∈ Finset.range n, i) • (ιMulti ℂ n x * ιMulti ℂ n y) := by
  induction n with
  | zero => simp [exteriorBilinearRowProduct,ιMulti_apply]
  | succ n ih =>
    let a := ι ℂ (x 0)
    let b := ι ℂ (y 0)
    let X := ιMulti ℂ n (x ∘ Fin.succ)
    let Y := ιMulti ℂ n (y ∘ Fin.succ)
    let s := ∑ i ∈ Finset.range n, i
    have hX : ιMulti ℂ (n+1) x = a*X := by
      unfold a X
      simp only [ιMulti_apply,List.ofFn_succ,List.prod_cons,Function.comp_def]
    have hY : ιMulti ℂ (n+1) y = b*Y := by
      unfold b Y
      simp only [ιMulti_apply,List.ofFn_succ,List.prod_cons,Function.comp_def]
    have hMove : b*X = (-1:ℂ)^n • (X*b) := by
      have h := exteriorGenerator_mul_list (y 0) (List.ofFn (x ∘ Fin.succ))
      simpa only [b,X,ιMulti_apply,List.map_ofFn,List.length_ofFn,Function.comp_def] using h
    unfold exteriorBilinearRowProduct
    rw [List.ofFn_succ,List.prod_cons]
    change (a*b)*exteriorBilinearRowProduct (x ∘ Fin.succ) (y ∘ Fin.succ) = _
    rw [ih,hX,hY,Finset.sum_range_succ]
    change (a*b)*((-1:ℂ)^s • (X*Y)) =
      (-1:ℂ)^(s+n) • ((a*X)*(b*Y))
    rw [Algebra.mul_smul_comm,pow_add,← smul_smul]
    congr 1
    rw [mul_assoc a b (X*Y),← mul_assoc b X Y,hMove,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
    simp only [mul_assoc]

def exteriorBilinearAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → V) : ExteriorAlgebra ℂ V :=
  ∑ i, ι ℂ (x i) * ι ℂ (∑ j, A i j • y j)

theorem exteriorBilinearAction_top_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → V) :
    (exteriorBilinearAction A x y)^n =
      n.factorial • exteriorBilinearRowProduct x (fun i ↦ ∑ j, A i j • y j) ∧
    (exteriorBilinearAction A x y)^(n+1) = 0 := by
  let z (i : Fin n) := ∑ j, A i j • y j
  let f (i : Fin n) := ι ℂ (x i)*ι ℂ (z i)
  have hc : (List.ofFn f).Pairwise Commute := List.pairwise_ofFn.mpr fun i j _ ↦
    exteriorGenerator_pair_commute _ _ _ _
  have hz : ∀ a ∈ List.ofFn f, a^2 = 0 := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact exteriorGenerator_pair_sq_zero (x i) (z i)
  have h := top_pow_list_sum_commuting_squareZero (List.ofFn f) hc hz
  rw [List.sum_ofFn,List.length_ofFn] at h
  exact h

/-- The normalized highest homogeneous term of the exterior exponential is the determinant
times the ordered top exterior product. -/
theorem exteriorBilinearAction_top_coefficient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → V) :
    ((n.factorial:ℂ)⁻¹) • (exteriorBilinearAction A x y)^n =
      (((-1:ℂ)^(∑ i ∈ Finset.range n, i))*A.det) • (ιMulti ℂ n x * ιMulti ℂ n y) := by
  rw [(exteriorBilinearAction_top_pow A x y).1,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n),one_smul,
    exteriorBilinearRowProduct_separate,exterior_iMulti_matrix_rows,
    Algebra.mul_smul_comm,smul_smul]

end NHBandPoisson
