module

public import NHBandPoisson.RankOneDetPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic

/-! A vertex contraction changes one rank-one direction linearly and two
rank-one directions by the same radial square root. -/

@[expose] public section

open Polynomial
open scoped Matrix Polynomial ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def rankThreeRadialDet (A : Matrix I I ℂ) (u v : I → ℂ) (U V : Fin 2 → I → ℂ)
    (s r : ℝ) : ℂ :=
  (A+∑ j, (r:ℂ) • Matrix.vecMulVec (U j) (V j)+(s:ℂ) • Matrix.vecMulVec u v).det

theorem rankThreeRadialDet_exists_affineCoeffs (A : Matrix I I ℂ) (u v : I → ℂ) (U V : Fin 2 → I → ℂ) :
    ∃ a b : Fin 3 → ℂ, ∀ s r : ℝ,
      rankThreeRadialDet A u v U V s r=∑ j : Fin 3, (a j+(s:ℂ)*b j)*(r:ℂ)^j.val := by
  let B := Matrix.vecMulVec u v
  let P (M : Matrix I I ℂ) := rankOneDetPolynomial M U V Finset.univ
  let Q := P (A+B)-P A
  have hP (M : Matrix I I ℂ) : (P M).natDegree≤2 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      rankOneDetPolynomial_natDegree_le M U V Finset.univ
  have hQ : Q.natDegree≤2 :=
    (natDegree_sub_le _ _).trans (max_le (hP _) (hP _))
  have hEval (p : ℂ[X]) (hp : p.natDegree≤2) (r : ℂ) :
      p.eval r=∑ j : Fin 3, p.coeff j.val*r^j.val := by
    have h := congrArg (evalRingHom r) (p.as_sum_range' 3 (by omega))
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ p.coeff k*r^k) 3]
    simpa only [map_sum,coe_evalRingHom,eval_monomial] using h
  refine ⟨fun j ↦ (P A).coeff j.val,fun j ↦ Q.coeff j.val,fun s r ↦ ?_⟩
  let N : Matrix I I ℂ := ∑ j, (r:ℂ) • Matrix.vecMulVec (U j) (V j)
  have hp (M : Matrix I I ℂ) : (P M).eval (r:ℂ)=(M+N).det :=
    rankOneDetPolynomial_eval M U V Finset.univ (r:ℂ)
  have hSwap : A+N+B=A+B+N := add_right_comm _ _ _
  change (A+N+(s:ℂ) • B).det=_
  rw [det_add_smul_vecMulVec_affine,hSwap,← hp (A+B),← hp A,
    ← eval_sub,hEval (P A) (hP A),hEval Q hQ,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end NHBandPoisson
