module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.RingDivision

/-! Reducing powers modulo the monic spectral polynomial gives the
quotient of a power alternant by the Vandermonde. The quotient is an
integer polynomial in the coefficients of the spectral polynomial. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
local notation "F" => Fin k

def ginibreWeylRemainderMatrix (p : R[X]) (n : F → ℕ) : Matrix F F R :=
  Matrix.of fun i j ↦ (X^(n j) %ₘ p).coeff i.val

theorem ginibrePowerEvaluation_eq_vandermonde_mul_remainders
    (p : R[X]) (hP : p.Monic) (hdeg : p.natDegree=k) (z : F → R)
    (hz : ∀ i, p.IsRoot (z i)) (n : F → ℕ) :
    (Matrix.of fun i j ↦ (z i)^(n j)) = Matrix.vandermonde z * ginibreWeylRemainderMatrix p n := by
  ext i j
  let q := (X^(n j) %ₘ p)
  have h₁ : p≠1 := by
    intro h
    have hd := j.isLt
    rw [h,natDegree_one] at hdeg
    omega
  have hq : q.natDegree < k := by
    rw [← hdeg]
    exact natDegree_modByMonic_lt _ hP h₁
  have hEval : q.eval (z i) = z i ^ n j := by
    have h := eval₂_modByMonic_eq_self_of_root (f := RingHom.id R)
      (p := X^(n j)) (q := p) (show p.eval (z i)=0 from hz i)
    simpa only [eval₂_id,eval_pow,eval_X] using h
  rw [Matrix.of_apply,← hEval,eval_eq_sum_range' hq,← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  change q.coeff l.val*(z i)^l.val = (z i)^l.val*q.coeff l.val
  exact mul_comm _ _

theorem det_ginibrePowerEvaluation_eq_vandermonde_mul_remainders
    (p : R[X]) (hP : p.Monic) (hdeg : p.natDegree=k) (z : F → R)
    (hz : ∀ i, p.IsRoot (z i)) (n : F → ℕ) :
    (Matrix.of fun i j ↦ (z i)^(n j)).det =
      (Matrix.vandermonde z).det*(ginibreWeylRemainderMatrix p n).det := by
  rw [ginibrePowerEvaluation_eq_vandermonde_mul_remainders p hP hdeg z hz n,Matrix.det_mul]

theorem ginibreWeylRemainderMatrix_map (p : R[X]) (hP : p.Monic) (n : F → ℕ) (f : R →+* S) :
    (ginibreWeylRemainderMatrix p n).map f = ginibreWeylRemainderMatrix (p.map f) n := by
  ext i j
  change f ((X^(n j) %ₘ p).coeff i.val) = ((X^(n j) %ₘ p.map f).coeff i.val)
  rw [← coeff_map,map_modByMonic _ hP,Polynomial.map_pow,Polynomial.map_X]

def ginibreUniversalMonic (k : ℕ) : (MvPolynomial (Fin k) ℤ)[X] :=
  X^k+∑ i : Fin k, Polynomial.monomial i.val (MvPolynomial.X i)

private theorem ginibreUniversalMonic_coeff_lower (k m : ℕ) :
    (∑ i : Fin k, Polynomial.monomial i.val (MvPolynomial.X i : MvPolynomial (Fin k) ℤ)).coeff m =
      if h : m<k then MvPolynomial.X (⟨m,h⟩ : Fin k) else 0 := by
  classical
  rw [finsetSum_coeff]
  by_cases h : m<k
  · rw [dite_eq_left h,Finset.sum_eq_single (⟨m,h⟩ : Fin k)]
    · exact coeff_monomial_same _ _
    · intro i _ hi
      exact coeff_monomial_of_ne _ (fun he ↦ hi (Fin.ext he.symm))
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    exact coeff_monomial_of_ne _ (fun he ↦ h (he ▸ i.isLt))

private theorem ginibreUniversalMonic_coeff (k m : ℕ) :
    (ginibreUniversalMonic k).coeff m =
      (if m=k then 1 else 0)+(if h : m<k then MvPolynomial.X (⟨m,h⟩ : Fin k) else 0) := by
  rw [ginibreUniversalMonic,coeff_add,coeff_X_pow,ginibreUniversalMonic_coeff_lower]

theorem ginibreUniversalMonic_monic (k : ℕ) : (ginibreUniversalMonic k).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one k
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [ginibreUniversalMonic_coeff,ite_eq_right (ne_of_gt hm),dite_eq_right (not_lt_of_ge hm.le)]
    exact zero_add _
  · rw [ginibreUniversalMonic_coeff,ite_eq_left rfl,dite_eq_right (lt_irrefl k),add_zero]

theorem ginibreUniversalMonic_map_coefficients (p : R[X]) (hP : p.Monic) (hdeg : p.natDegree=k) :
    (ginibreUniversalMonic k).map (MvPolynomial.eval₂Hom (Int.castRingHom R)
      (fun i : F ↦ p.coeff i.val)) = p := by
  ext m
  rw [coeff_map,ginibreUniversalMonic_coeff]
  rcases lt_trichotomy m k with h | h | h
  · simp [ne_of_lt h,dite_eq_left h]
  · subst m
    rw [ite_eq_left rfl,dite_eq_right (lt_irrefl k),add_zero,map_one,← hdeg,hP.coeff_natDegree]
  · rw [ite_eq_right (ne_of_gt h),dite_eq_right (not_lt_of_ge h.le),add_zero,map_zero,
      coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ h)]

def ginibreUniversalWeylCharacter (n : F → ℕ) : MvPolynomial F ℤ :=
  (ginibreWeylRemainderMatrix (ginibreUniversalMonic k) n).det

theorem eval_ginibreUniversalWeylCharacter (p : R[X]) (hP : p.Monic) (hdeg : p.natDegree=k)
    (n : F → ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom R) (fun i : F ↦ p.coeff i.val)
      (ginibreUniversalWeylCharacter n) = (ginibreWeylRemainderMatrix p n).det := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : F ↦ p.coeff i.val)
  change f (ginibreWeylRemainderMatrix (ginibreUniversalMonic k) n).det=_
  rw [RingHom.map_det]
  change ((ginibreWeylRemainderMatrix (ginibreUniversalMonic k) n).map f).det = _
  rw [ginibreWeylRemainderMatrix_map _ (ginibreUniversalMonic_monic k),
    ginibreUniversalMonic_map_coefficients p hP hdeg]

end NHBandPoisson
