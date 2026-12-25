module

public import NHBandPoisson.CrossoverArcPhysicalBorderComparison

/-! A bound for the change of a base-normalized canonical determinant
when the causal operator and the two-column input border are changed. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
local notation "M" => Matrix I I ℂ
local notation "P" => Matrix I N ℂ
local notation "Q" => Matrix N I ℂ
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverArcCanonicalNormalizedShift (S : M) (V : P) (E : Q) : Matrix (I⊕N) (I⊕N) ℂ :=
  Matrix.fromBlocks S V E (-(1:Matrix N N ℂ))

theorem det_crossoverArcCanonicalBorder_div_eq_det₂
    (D S : M) (V : P) (E : Q) (hD : IsUnit D.det) (hT : (D⁻¹*S).trace=0) :
    (Matrix.fromBlocks (D+S) V E (0:Matrix N N ℂ)).det/D.det=
      Complex.exp (-(Fintype.card N:ℂ))*
        crossoverFiniteDet₂ (crossoverArcCanonicalNormalizedShift (D⁻¹*S) (D⁻¹*V) E) := by
  let K := crossoverArcCanonicalNormalizedShift (D⁻¹*S) (D⁻¹*V) E
  let A := Matrix.fromBlocks D 0 0 (1:Matrix N N ℂ)
  have hMain : A*(1+K)=Matrix.fromBlocks (D+S) V E (0:Matrix N N ℂ) := by
    change A*(1+Matrix.fromBlocks (D⁻¹*S) (D⁻¹*V) E (-1))=_
    rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_add,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_add,← Matrix.mul_assoc D D⁻¹,
      Matrix.mul_nonsing_inv _ hD,Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,
      add_zero,zero_add,add_neg_cancel]
  have hA : A.det=D.det := by simp [A]
  have hK : K.trace=-(Fintype.card N:ℂ) := by
    simp only [K,crossoverArcCanonicalNormalizedShift,ginibreTrace_fromBlocks,hT,zero_add,
      Matrix.trace_neg,Matrix.trace_one]
  rw [← hMain,Matrix.det_mul,hA,mul_comm D.det,mul_div_cancel_right₀ _ (isUnit_iff_ne_zero.mp hD)]
  change (1+K).det=Complex.exp (-(Fintype.card N:ℂ))*crossoverFiniteDet₂ K
  rw [crossoverFiniteDet₂,hK,neg_neg,← mul_assoc, mul_comm (Complex.exp (-(Fintype.card N:ℂ))) (1+K).det,
    mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

omit [DecidableEq I] in
private theorem arcRectangularFrobeniusSq_le_card_mul (A : P) :
    (∑ j : N,∑ i : I,‖A i j‖^2)≤(Fintype.card N:ℝ)*‖A‖^2 := by
  have hs (j : N) : (∑ i : I,‖A i j‖^2)≤‖A‖^2 := by
    let e : N→ℂ := Pi.single j 1
    let x : EuclideanSpace ℂ N := (EuclideanSpace.equiv N ℂ).symm e
    have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A x) 2
    rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
    change (∑ i : I,‖(A *ᵥ e) i‖^2)≤‖A‖^2*(∑ i : N,‖e i‖^2) at h
    rw [show A *ᵥ e=A.col j from Matrix.mulVec_single_one _ _] at h
    have hV (i : N) : ‖e i‖^2=if i=j then 1 else (0:ℝ) := by
      by_cases hij : i=j <;> simp [e,hij]
    simpa only [hV,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one,Matrix.col_apply] using h
  exact (Finset.sum_le_sum fun j _ ↦ hs j).trans_eq (by simp)

theorem ginibreComplexFrobeniusSq_crossoverArcCanonicalNormalizedShift_sub_le
    (S T : M) (V W : P) (E : Q) :
    HS (crossoverArcCanonicalNormalizedShift S V E-crossoverArcCanonicalNormalizedShift T W E)≤
      HS (S-T)+(Fintype.card N:ℝ)*‖V-W‖^2 := by
  have h : crossoverArcCanonicalNormalizedShift S V E-crossoverArcCanonicalNormalizedShift T W E=
      Matrix.fromBlocks (S-T) (V-W) 0 (0:Matrix N N ℂ) := by
    ext (i|i) (j|j) <;> simp [crossoverArcCanonicalNormalizedShift]
  rw [h]
  have hEq : HS (Matrix.fromBlocks (S-T) (V-W) 0 (0:Matrix N N ℂ))=
      HS (S-T)+(∑ j : N,∑ i : I,‖(V-W) i j‖^2) := by
    simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,
      norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero]
  rw [hEq]
  exact add_le_add_right (arcRectangularFrobeniusSq_le_card_mul (V-W)) _

theorem ginibreComplexFrobeniusSq_crossoverArcCanonicalNormalizedShift_le (S : M) (V : P) (E : Q) :
    HS (crossoverArcCanonicalNormalizedShift S V E)≤HS S+(Fintype.card N:ℝ)*(‖V‖^2+‖E‖^2+1) := by
  have hId (i j : N) : ‖(-(1:Matrix N N ℂ)) i j‖^2=if i=j then 1 else (0:ℝ) := by
    by_cases h : i=j <;> simp [h]
  have hE : (∑ j : I,∑ i : N,‖E i j‖^2)≤(Fintype.card N:ℝ)*‖E‖^2 := by
    have h := arcRectangularFrobeniusSq_le_card_mul Eᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h
    simp only [Matrix.conjTranspose_apply,norm_star] at h
    rwa [Finset.sum_comm]
  have hV := arcRectangularFrobeniusSq_le_card_mul V
  unfold crossoverArcCanonicalNormalizedShift ginibreComplexFrobeniusSq
  simp only [Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,hId,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  nlinarith only [hE,hV]

theorem norm_det_crossoverArcCanonicalBorder_div_sub_le
    (D S T : M) (V W : P) (E : Q) (hD : IsUnit D.det) (hS : (D⁻¹*S).trace=0) (hT : T.trace=0)
    {H : ℝ} (h1 : HS (crossoverArcCanonicalNormalizedShift (D⁻¹*S) (D⁻¹*V) E)≤H)
    (h2 : HS (crossoverArcCanonicalNormalizedShift T W E)≤H) :
    ‖(Matrix.fromBlocks (D+S) V E (0:Matrix N N ℂ)).det/D.det-
      (Matrix.fromBlocks (1+T) W E (0:Matrix N N ℂ)).det‖≤
      Real.exp (4*H+1-(Fintype.card N:ℝ))*
        Real.sqrt (HS (D⁻¹*S-T)+(Fintype.card N:ℝ)*‖D⁻¹*V-W‖^2) := by
  rw [det_crossoverArcCanonicalBorder_div_eq_det₂ D S V E hD hS]
  have h := det_crossoverArcCanonicalBorder_div_eq_det₂ (1:M) T W E (by simp) (by simpa using hT)
  simp only [Matrix.det_one,div_one,inv_one,Matrix.one_mul] at h
  rw [h,← mul_sub,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.natCast_re]
  have hF := norm_crossoverFiniteDet₂_sub_le
    (crossoverArcCanonicalNormalizedShift T W E) (crossoverArcCanonicalNormalizedShift (D⁻¹*S) (D⁻¹*V) E)
  have hΔ := ginibreComplexFrobeniusSq_crossoverArcCanonicalNormalizedShift_sub_le (D⁻¹*S) T (D⁻¹*V) W E
  have hExp : Real.exp (2*(HS (crossoverArcCanonicalNormalizedShift T W E)+
      HS (crossoverArcCanonicalNormalizedShift (D⁻¹*S) (D⁻¹*V) E))+1)≤Real.exp (4*H+1) :=
    Real.exp_le_exp.mpr (by linarith only [h1,h2])
  refine (mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul hExp
    (Real.sqrt_le_sqrt hΔ) (Real.sqrt_nonneg _) (Real.exp_nonneg _))) (Real.exp_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

end NHBandPoisson
