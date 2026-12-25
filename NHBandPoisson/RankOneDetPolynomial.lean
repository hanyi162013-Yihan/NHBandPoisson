module

public import NHBandPoisson.RankOneDetAffine
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A sum of rank-one affine directions gives a determinant polynomial
of degree at most the number of directions. -/

@[expose] public section

open scoped Matrix Polynomial

namespace NHBandPoisson

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq J]

noncomputable def rankOneDetPolynomial (A : Matrix I I R) (u v : J → I → R) (s : Finset J) : R[X] :=
  (A.map Polynomial.C+∑ j∈s, (Polynomial.X : R[X]) •
    Matrix.vecMulVec (fun i ↦ Polynomial.C (u j i)) (fun i ↦ Polynomial.C (v j i))).det

theorem rankOneDetPolynomial_insert (A : Matrix I I R) (u v : J → I → R) {s : Finset J} {j : J}
    (hj : j∉s) :
    rankOneDetPolynomial A u v (insert j s)=
      rankOneDetPolynomial A u v s+Polynomial.X*
        (rankOneDetPolynomial (A+Matrix.vecMulVec (u j) (v j)) u v s-rankOneDetPolynomial A u v s) := by
  let Q : Matrix I I R[X] := ∑ k∈s, (Polynomial.X : R[X]) •
    Matrix.vecMulVec (fun i ↦ Polynomial.C (u k i)) (fun i ↦ Polynomial.C (v k i))
  let U := fun i ↦ Polynomial.C (u j i)
  let V := fun i ↦ Polynomial.C (v j i)
  let B := Matrix.vecMulVec U V
  have hA : (A+Matrix.vecMulVec (u j) (v j)).map Polynomial.C = A.map Polynomial.C+B := by
    ext i k
    simp only [Matrix.map_apply,Matrix.add_apply,map_add,Matrix.vecMulVec_apply,map_mul,B,U,V]
  have hFirst : A.map Polynomial.C+(∑ k∈insert j s, (Polynomial.X : R[X]) •
       Matrix.vecMulVec (fun i ↦ Polynomial.C (u k i)) (fun i ↦ Polynomial.C (v k i)))=
      A.map Polynomial.C+Q+(Polynomial.X : R[X]) • B := by
    rw [Finset.sum_insert hj]
    change A.map Polynomial.C+((Polynomial.X : R[X]) • B+Q)=_
    abel
  unfold rankOneDetPolynomial
  rw [hFirst,hA]
  change (A.map Polynomial.C+Q+(Polynomial.X : R[X]) • B).det=
    (A.map Polynomial.C+Q).det+Polynomial.X*((A.map Polynomial.C+B+Q).det-(A.map Polynomial.C+Q).det)
  rw [det_add_smul_vecMulVec_affine]
  have hSwap : A.map Polynomial.C+Q+B=A.map Polynomial.C+B+Q := add_right_comm _ _ _
  rw [hSwap]

theorem rankOneDetPolynomial_natDegree_le (A : Matrix I I R) (u v : J → I → R) (s : Finset J) :
    (rankOneDetPolynomial A u v s).natDegree≤s.card := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp only [rankOneDetPolynomial,Finset.sum_empty,add_zero,Finset.card_empty]
    change (Polynomial.C.mapMatrix A).det.natDegree≤0
    rw [← RingHom.map_det Polynomial.C A]
    simp
  | insert j s hj ih =>
    rw [rankOneDetPolynomial_insert A u v hj,Finset.card_insert_of_notMem hj]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (ih A).trans (Nat.le_succ _)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hSub : (rankOneDetPolynomial (A+Matrix.vecMulVec (u j) (v j)) u v s-
          rankOneDetPolynomial A u v s).natDegree≤s.card :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (ih _) (ih _))
      have hX : (Polynomial.X : R[X]).natDegree≤1 := Polynomial.natDegree_X_le
      omega

theorem rankOneDetPolynomial_eval (A : Matrix I I R) (u v : J → I → R) (s : Finset J) (x : R) :
    (rankOneDetPolynomial A u v s).eval x=(A+∑ j∈s, x • Matrix.vecMulVec (u j) (v j)).det := by
  change Polynomial.evalRingHom x (_ : R[X])=_
  unfold rankOneDetPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i k
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.add_apply,map_add,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,map_sum,Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]

end NHBandPoisson
