module

public import NHBandPoisson.RankOneDetRadial

/-! The even part of the fourth determinant moment is polynomial after
the radial relation is substituted. -/

@[expose] public section

open Polynomial
open scoped Matrix Polynomial ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def radialDetAffinePolynomial (a b : ℂ) : ℂ[X] :=
  C a+X*C b

theorem radialDetAffinePolynomial_natDegree_le (a b : ℂ) :
    (radialDetAffinePolynomial a b).natDegree≤1 := by
  unfold radialDetAffinePolynomial
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  simp

noncomputable def radialDetSquarePolynomial (q : ℝ) : ℂ[X] :=
  1-C (q:ℂ)*X^2

theorem radialDetSquarePolynomial_natDegree_le (q : ℝ) :
    (radialDetSquarePolynomial q).natDegree≤2 := by
  unfold radialDetSquarePolynomial
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  simp

noncomputable def radialDetConjPolynomial (P : ℂ[X]) : ℂ[X] :=
  P.map (starRingEnd ℂ)

theorem radialDetConjPolynomial_eval (P : ℂ[X]) (s : ℝ) :
    (radialDetConjPolynomial P).eval (s:ℂ)=conj (P.eval (s:ℂ)) := by
  unfold radialDetConjPolynomial
  simpa only [Complex.conj_ofReal] using (eval_map_apply (f := starRingEnd ℂ) (p := P) (s:ℂ))

noncomputable def radialDetSymmFourthPolynomial (T P Q : ℂ[X]) : ℂ[X] :=
  (P*radialDetConjPolynomial P+T*(Q*radialDetConjPolynomial Q))^2+
    T*(P*radialDetConjPolynomial Q+Q*radialDetConjPolynomial P)^2

theorem radialDetSymmFourthPolynomial_natDegree_le (T P Q : ℂ[X])
    (hT : T.natDegree≤2) (hP : P.natDegree≤3) (hQ : Q.natDegree≤1) :
    (radialDetSymmFourthPolynomial T P Q).natDegree≤12 := by
  have hPc : (radialDetConjPolynomial P).natDegree≤3 := natDegree_map_le.trans hP
  have hQc : (radialDetConjPolynomial Q).natDegree≤1 := natDegree_map_le.trans hQ
  have boundMul (A B : ℂ[X]) {a b : ℕ} (ha : A.natDegree≤a) (hb : B.natDegree≤b) :
      (A*B).natDegree≤a+b := natDegree_mul_le.trans (add_le_add ha hb)
  have boundAdd (A B : ℂ[X]) {a : ℕ} (ha : A.natDegree≤a) (hb : B.natDegree≤a) :
      (A+B).natDegree≤a := (natDegree_add_le _ _).trans (max_le ha hb)
  unfold radialDetSymmFourthPolynomial
  refine boundAdd _ _ (natDegree_pow_le_of_le 2 (boundAdd _ _ (boundMul _ _ hP hPc) ?_)) ?_
  · exact (boundMul _ _ hT (boundMul _ _ hQ hQc)).trans (by decide)
  · exact (boundMul _ _ hT (natDegree_pow_le_of_le 2
      (boundAdd _ _ (boundMul _ _ hP hQc) ((boundMul _ _ hQ hPc).trans (by decide))))).trans (by decide)

theorem radialDetSymmFourthPolynomial_eval (T P Q : ℂ[X]) (s r : ℝ)
    (hT : T.eval (s:ℂ)=(r:ℂ)^2) :
    (radialDetSymmFourthPolynomial T P Q).eval (s:ℂ)=
      (((‖P.eval (s:ℂ)+(r:ℂ)*Q.eval (s:ℂ)‖^4+
         ‖P.eval (s:ℂ)-(r:ℂ)*Q.eval (s:ℂ)‖^4)/2 : ℝ):ℂ) := by
  unfold radialDetSymmFourthPolynomial
  simp only [eval_add,eval_pow,eval_mul,radialDetConjPolynomial_eval,hT]
  have hNorm (z : ℂ) : ((‖z‖^4 : ℝ):ℂ)=(z*conj z)^2 := by
    rw [Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_pow]
    congr 1
    ring
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,hNorm,
    map_add,map_sub,map_mul,Complex.conj_ofReal]
  ring

theorem exists_rankThreeRadialDet_symmFourthPolynomial (A : Matrix I I ℂ)
    (u v : I → ℂ) (U V : Fin 2 → I → ℂ) (q : ℝ) :
    ∃ p : ℂ[X], p.natDegree≤12 ∧ ∀ s r : ℝ, r^2=1-q*s^2 →
      p.eval (s:ℂ)=
        (((‖rankThreeRadialDet A u v U V s r‖^4+‖rankThreeRadialDet A u v U V s (-r)‖^4)/2 : ℝ):ℂ) := by
  obtain ⟨a,b,h⟩ := rankThreeRadialDet_exists_affineCoeffs A u v U V
  let T := radialDetSquarePolynomial q
  let S := fun j ↦ radialDetAffinePolynomial (a j) (b j)
  let P := S 0+T*S 2
  let Q := S 1
  have hT := radialDetSquarePolynomial_natDegree_le q
  have hS (j : Fin 3) : (S j).natDegree≤1 := radialDetAffinePolynomial_natDegree_le _ _
  have hP : P.natDegree≤3 := by
    refine (natDegree_add_le _ _).trans (max_le ((hS 0).trans (by decide)) ?_)
    exact natDegree_mul_le.trans (add_le_add hT (hS 2))
  refine ⟨radialDetSymmFourthPolynomial T P Q,radialDetSymmFourthPolynomial_natDegree_le _ _ _ hT hP (hS 1),?_⟩
  intro s r hr
  have hTs : T.eval (s:ℂ)=(r:ℂ)^2 := by
    have hcast := congrArg Complex.ofReal hr
    push_cast at hcast
    simpa only [T,radialDetSquarePolynomial,eval_sub,eval_one,eval_C,eval_X,eval_mul,eval_pow] using hcast.symm
  have hPos : P.eval (s:ℂ)+(r:ℂ)*Q.eval (s:ℂ)=rankThreeRadialDet A u v U V s r := by
    rw [h,Fin.sum_univ_three]
    simp only [P,Q,S,radialDetAffinePolynomial,eval_add,eval_mul,eval_C,eval_X,
      hTs,Fin.val_zero,Fin.val_one,pow_zero,pow_one]
    have : (2 : Fin 3).val=2 := rfl
    rw [this]
    ring
  have hNeg : P.eval (s:ℂ)-(r:ℂ)*Q.eval (s:ℂ)=rankThreeRadialDet A u v U V s (-r) := by
    rw [h,Fin.sum_univ_three]
    simp only [P,Q,S,radialDetAffinePolynomial,eval_add,eval_mul,eval_C,eval_X,
      hTs,Fin.val_zero,Fin.val_one,pow_zero,pow_one,Complex.ofReal_neg]
    have : (2 : Fin 3).val=2 := rfl
    rw [this]
    ring
  rw [radialDetSymmFourthPolynomial_eval _ _ _ s r hTs,hPos,hNeg]

end NHBandPoisson
