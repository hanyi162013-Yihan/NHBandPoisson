module

public import NHBandPoisson.CrossoverPositiveCriticalTraceWords
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! The coefficient of degree j in the critical positive chart uses
only words of length j. This gives a fixed-length trace walk for every
term in each Gaussian contraction. -/

@[expose] public noncomputable section

open Polynomial
open scoped BigOperators

namespace NHBandPoisson

local notation "A" => CrossoverPositiveWordAlgebra
local notation "U" => CrossoverPositiveWord

private def wordDegree (d : ℕ) (x : A) : Prop :=
  ∀ w : U,(FreeMonoid.toList w).length≠d → x.coeff w=0

private theorem wordDegree_mul {a b : ℕ} {x y : A} (hx : wordDegree a x) (hy : wordDegree b y) :
    wordDegree (a+b) (x*y) := by
  classical
  intro w hw
  rw [MonoidAlgebra.mul_def]
  simp only [MonoidAlgebra.coeff_finsuppSum,Finsupp.sum_apply,MonoidAlgebra.coeff_single]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hu' : (FreeMonoid.toList u).length=a := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hu) (hx u h)
  have hv' : (FreeMonoid.toList v).length=b := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hv) (hy v h)
  have h : u*v≠w := by
    rintro rfl
    exact hw (by rw [FreeMonoid.toList_mul,List.length_append,hu',hv'])
  exact Finsupp.single_eq_of_ne h.symm

private theorem wordDegree_single {d : ℕ} {u : U} (h : (FreeMonoid.toList u).length=d) (c : ℚ) :
    wordDegree d (MonoidAlgebra.single u c) := by
  intro w hw
  have hne : w≠u := fun he ↦ hw (he.symm ▸ h)
  exact Finsupp.single_eq_of_ne hne

private theorem wordDegree_one : wordDegree 0 (1:A) := by
  rw [MonoidAlgebra.one_def]
  exact wordDegree_single (d:=0) (u:=1) (by simp) 1

private theorem wordDegree_letter (i : Fin 6) : wordDegree 1 (crossoverPositiveWordLetter i) := by
  change wordDegree 1 (MonoidAlgebra.single (FreeMonoid.of i) (1:ℚ))
  exact wordDegree_single (d:=1) (u:=FreeMonoid.of i) (by simp) 1

private theorem wordDegree_neg {d : ℕ} {x : A} (hx : wordDegree d x) : wordDegree d (-x) := by
  intro w hw
  change -(x.coeff w)=0
  rw [hx w hw,neg_zero]

private theorem wordDegree_smul {d : ℕ} {x : A} (hx : wordDegree d x) (r : ℚ) : wordDegree d (r • x) :=
  fun w hw ↦ by rw [MonoidAlgebra.coeff_smul_apply,hx w hw,smul_zero]

private theorem wordDegree_pow {x : A} (hx : wordDegree 1 x) (n : ℕ) : wordDegree n (x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using wordDegree_one
  | succ n ih =>
    rw [pow_succ]
    exact wordDegree_mul ih hx

private def wordPolynomialDegree (P : Polynomial A) : Prop :=
  ∀ j,wordDegree j (P.coeff j)

private theorem wordPolynomialDegree_monomial {j : ℕ} {x : A} (h : wordDegree j x) :
    wordPolynomialDegree (monomial j x) := by
  intro n w hw
  rw [Polynomial.coeff_monomial]
  split_ifs with hn
  · subst n
    exact h w hw
  · rfl

private theorem wordPolynomialDegree_one : wordPolynomialDegree (1:Polynomial A) := by
  rw [← Polynomial.monomial_zero_one]
  exact wordPolynomialDegree_monomial wordDegree_one

private theorem wordPolynomialDegree_add {P Q : Polynomial A}
    (hP : wordPolynomialDegree P) (hQ : wordPolynomialDegree Q) : wordPolynomialDegree (P+Q) := by
  intro j w hw
  rw [Polynomial.coeff_add,MonoidAlgebra.coeff_add,Finsupp.add_apply,hP j w hw,hQ j w hw,add_zero]

private theorem wordPolynomialDegree_sub {P Q : Polynomial A}
    (hP : wordPolynomialDegree P) (hQ : wordPolynomialDegree Q) : wordPolynomialDegree (P-Q) := by
  intro j w hw
  rw [Polynomial.coeff_sub]
  change (P.coeff j).coeff w-(Q.coeff j).coeff w=0
  rw [hP j w hw,hQ j w hw,sub_zero]

private theorem wordPolynomialDegree_smul {P : Polynomial A} (hP : wordPolynomialDegree P) (r : ℚ) :
    wordPolynomialDegree (r • P) := by
  intro j
  rw [Polynomial.coeff_smul]
  exact wordDegree_smul (hP j) r

private theorem wordPolynomialDegree_mul {P Q : Polynomial A}
    (hP : wordPolynomialDegree P) (hQ : wordPolynomialDegree Q) : wordPolynomialDegree (P*Q) := by
  intro j w hw
  rw [Polynomial.coeff_mul,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have h := Finset.mem_antidiagonal.mp hp
  exact wordDegree_mul (hP p.1) (hQ p.2) w (h.symm ▸ hw)

private theorem wordPolynomialDegree_pow {P : Polynomial A} (hP : wordPolynomialDegree P) (n : ℕ) :
    wordPolynomialDegree (P^n) := by
  induction n with
  | zero => simpa only [pow_zero] using wordPolynomialDegree_one
  | succ n ih =>
    rw [pow_succ]
    exact wordPolynomialDegree_mul ih hP

private theorem wordPolynomialDegree_exp {x : A} (hx : wordDegree 1 x) :
    wordPolynomialDegree (crossoverPositiveWordExp x) := by
  intro j w hw
  unfold crossoverPositiveWordExp
  simp only [Polynomial.finsetSum_coeff,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun n _ ↦
    wordPolynomialDegree_monomial (wordDegree_smul (wordDegree_pow hx n) _) j w hw

private theorem wordPolynomialDegree_neumann {x : A} (hx : wordDegree 1 x) :
    wordPolynomialDegree (crossoverPositiveWordNeumann x) := by
  unfold crossoverPositiveWordNeumann
  exact wordPolynomialDegree_add (wordPolynomialDegree_sub (wordPolynomialDegree_add
    (wordPolynomialDegree_sub wordPolynomialDegree_one (wordPolynomialDegree_monomial hx))
    (wordPolynomialDegree_monomial (wordDegree_pow hx 2)))
    (wordPolynomialDegree_monomial (wordDegree_pow hx 3)))
    (wordPolynomialDegree_monomial (wordDegree_pow hx 4))

private theorem wordPolynomialDegree_criticalGram :
    wordPolynomialDegree crossoverPositiveCriticalGramWordPolynomial := by
  unfold crossoverPositiveCriticalGramWordPolynomial
  dsimp only
  have hD := wordPolynomialDegree_exp (wordDegree_neg (wordDegree_letter 0))
  have hE := wordPolynomialDegree_exp (wordDegree_letter 3)
  have hL := wordPolynomialDegree_add wordPolynomialDegree_one
    (wordPolynomialDegree_monomial (wordDegree_neg (wordDegree_letter 1)))
  have hR := wordPolynomialDegree_add wordPolynomialDegree_one
    (wordPolynomialDegree_monomial (wordDegree_neg (wordDegree_letter 2)))
  have hB := wordPolynomialDegree_neumann (wordDegree_neg (wordDegree_letter 4))
  have hC := wordPolynomialDegree_neumann (wordDegree_neg (wordDegree_letter 5))
  exact wordPolynomialDegree_sub (wordPolynomialDegree_smul (wordPolynomialDegree_add
    (wordPolynomialDegree_add (wordPolynomialDegree_mul (wordPolynomialDegree_mul hD hL)
      (wordPolynomialDegree_mul hR hD)) wordPolynomialDegree_one)
    (wordPolynomialDegree_mul (wordPolynomialDegree_mul hB hE) (wordPolynomialDegree_mul hE hC))) _)
    wordPolynomialDegree_one

theorem length_of_mem_crossoverPositiveCriticalActionWordSupport (j : ℕ) (w : U)
    (h : w∈(crossoverPositiveCriticalActionWordPolynomial.coeff j).coeff.support) :
    (FreeMonoid.toList w).length=j := by
  have hG := wordPolynomialDegree_criticalGram
  have hA : wordPolynomialDegree crossoverPositiveCriticalActionWordPolynomial := by
    unfold crossoverPositiveCriticalActionWordPolynomial
    exact wordPolynomialDegree_add (wordPolynomialDegree_add (wordPolynomialDegree_add hG
      (wordPolynomialDegree_smul (wordPolynomialDegree_pow hG 2) _))
      (wordPolynomialDegree_smul (wordPolynomialDegree_pow hG 3) _))
      (wordPolynomialDegree_smul (wordPolynomialDegree_pow hG 4) _)
  by_contra hn
  exact (Finsupp.mem_support_iff.mp h) (hA j w hn)

end NHBandPoisson
