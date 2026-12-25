module

public import NHBandPoisson.GinibreUnitaryWeylConvolution
public import Mathlib.Algebra.Polynomial.Taylor

/-! The Weyl character at the identity is the Vandermonde of the
frequencies divided by the product of the factorials. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

private theorem coeff_taylor_one_remainder_X_pow (i : F) (n : ℕ) :
    (taylor (1:ℂ) (X^n %ₘ (X-1)^k)).coeff i.val = (n.choose i.val : ℂ) := by
  let p : ℂ[X] := (X-1)^k
  have hP : taylor (1:ℂ) p = X^k := by
    dsimp [p]
    rw [taylor_pow, map_sub, taylor_X, taylor_one, add_sub_cancel_right]
  have he := congrArg (fun q : ℂ[X] ↦ (taylor (1:ℂ) q).coeff i.val)
    (modByMonic_add_div (X^n : ℂ[X]) p)
  change (taylor (1:ℂ) (X^n %ₘ p + p*(X^n /ₘ p))).coeff i.val =
    (taylor (1:ℂ) (X^n)).coeff i.val at he
  rw [map_add, taylor_mul, hP, coeff_add, coeff_X_pow_mul', ite_eq_right (not_le_of_gt i.isLt),
    add_zero, taylor_X_pow, C_1, coeff_X_add_one_pow] at he
  exact he

theorem det_ginibreWeylRemainderMatrix_identity (n : F → ℕ) :
    (ginibreWeylRemainderMatrix ((X-1)^k : ℂ[X]) n).det =
      (Matrix.of fun i j : F ↦ ((n j).choose i.val : ℂ)).det := by
  let p : ℂ[X] := (X-1)^k
  let T : M := Matrix.of fun i j ↦ (j.val.choose i.val : ℂ)
  let Q := ginibreWeylRemainderMatrix p n
  have hT : T.det=1 := by
    have htri : T.IsUpperTriangular := by
      intro i j hij
      change (j.val.choose i.val : ℂ)=0
      change j.val < i.val at hij
      rw [Nat.choose_eq_zero_of_lt hij, Nat.cast_zero]
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [T]
  have hprod : T*Q = Matrix.of (fun i j : F ↦ ((n j).choose i.val : ℂ)) := by
    ext i j
    let q : ℂ[X] := X^(n j) %ₘ p
    have hmonic : p.Monic := by
      simpa [p] using (monic_X_sub_C (1:ℂ)).pow k
    have hpdeg : p.natDegree=k := by
      change ((X-C (1:ℂ))^k).natDegree = k
      rw [(monic_X_sub_C (1:ℂ)).natDegree_pow, natDegree_X_sub_C, mul_one]
    have hne : p≠1 := by
      intro he
      rw [he, natDegree_one] at hpdeg
      have hi := i.isLt
      omega
    have hq : q.natDegree<k := by
      rw [← hpdeg]
      exact natDegree_modByMonic_lt _ hmonic hne
    have hsum : q = ∑ l : F, C (q.coeff l.val)*X^l.val := by
      rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ C (q.coeff l)*X^l)]
      exact q.as_sum_range_C_mul_X_pow' hq
    have hcoeff := congrArg (fun q : ℂ[X] ↦ (taylor (1:ℂ) q).coeff i.val) hsum
    change (taylor (1:ℂ) q).coeff i.val = _ at hcoeff
    rw [coeff_taylor_one_remainder_X_pow i (n j)] at hcoeff
    simp only [map_sum, finsetSum_coeff, taylor_mul, taylor_C, taylor_X_pow, C_1, coeff_C_mul,
      coeff_X_add_one_pow] at hcoeff
    rw [Matrix.mul_apply, Matrix.of_apply]
    rw [hcoeff]
    exact Finset.sum_congr rfl (fun l _ ↦ mul_comm _ _)
  have hd := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hT, one_mul] at hd
  exact hd

theorem factorial_mul_det_ginibreChooseMatrix (n : F → ℕ) :
    (∏ i : F, (i.val.factorial : ℂ)) *
      (Matrix.of fun i j : F ↦ ((n j).choose i.val : ℂ)).det =
      (Matrix.vandermonde fun i : F ↦ (n i : ℂ)).det := by
  let B : M := Matrix.of fun i j ↦ ((n i).choose j.val : ℂ)
  let D : M := Matrix.of fun i j ↦ (descPochhammer ℂ j.val).eval (n i : ℂ)
  have hD : D.det = (Matrix.vandermonde fun i : F ↦ (n i : ℂ)).det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i : F ↦ (n i : ℂ))
      (fun j ↦ descPochhammer ℂ j.val) (fun j ↦ descPochhammer_natDegree ℂ j.val)
      (fun j ↦ monic_descPochhammer ℂ j.val)).symm
  have hE : D = Matrix.of (fun i j : F ↦ (j.val.factorial : ℂ)*B i j) := by
    ext i j
    change (descPochhammer ℂ j.val).eval (n i : ℂ) =
      (j.val.factorial : ℂ)*((n i).choose j.val : ℂ)
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  rw [hE] at hD
  have hEt : (Matrix.of fun i j : F ↦ (j.val.factorial : ℂ)*B i j).det =
      B.det * ∏ i : F, (i.val.factorial : ℂ) := by
    simpa only [mul_comm] using Matrix.det_mul_row (fun j : F ↦ (j.val.factorial : ℂ)) B
  rw [hEt] at hD
  rw [← Matrix.det_transpose B] at hD
  exact (mul_comm _ _).trans hD

theorem ginibreUnitaryWeylCharacter_one_eq_vandermonde (m : ℤ) (n : F → ℕ) :
    ginibreUnitaryWeylCharacter m n (1:U) =
      (Matrix.vandermonde fun i : F ↦ (n i : ℂ)).det / (∏ i : F, (i.val.factorial : ℂ)) := by
  have hP : (∏ i : F, (i.val.factorial : ℂ)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by exact_mod_cast i.val.factorial_ne_zero)
  unfold ginibreUnitaryWeylCharacter
  change (Matrix.det (1:M))^m * (ginibreWeylRemainderMatrix (Matrix.charpoly (1:M)) n).det = _
  rw [Matrix.det_one, _root_.one_zpow, one_mul, Matrix.charpoly_one, Fintype.card_fin,
    det_ginibreWeylRemainderMatrix_identity]
  exact (eq_div_iff hP).mpr ((mul_comm _ _).trans (factorial_mul_det_ginibreChooseMatrix n))

end NHBandPoisson
