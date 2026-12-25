module

public import NHBandPoisson.CrossoverConeWeylRatio

/-! The cone metric in logarithmic eigenvalue and angular coordinates
has Euclidean radial coefficients and hyperbolic root coefficients. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

def crossoverConeSpectralPoint {I : Type*} [DecidableEq I] (x : I→ℝ) : Matrix I I ℂ :=
  Matrix.diagonal fun i ↦ (Real.exp (x i):ℂ)

theorem trace_crossoverConeSpectralMetric {I : Type*} [DecidableEq I] [Fintype I]
    (x : I→ℝ) (V : Matrix I I ℂ) (hV : V.IsHermitian) :
    trace (((crossoverConeSpectralPoint x)⁻¹*V)*((crossoverConeSpectralPoint x)⁻¹*V)) =
      ((∑ i,∑ j,Real.exp (-x i-x j)*Complex.normSq (V i j):ℝ):ℂ) := by
  have hInv : (crossoverConeSpectralPoint x)⁻¹=Matrix.diagonal (fun i ↦ (Real.exp (-x i):ℂ)) := by
    unfold crossoverConeSpectralPoint
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    change (Real.exp (x i):ℂ)*(Real.exp (-x i):ℂ)=1
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hConj (i j : I) : conj (V i j)=V j i := by
    have h := congrArg (fun A : Matrix I I ℂ ↦ A j i) hV.eq
    exact h
  rw [hInv]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  have h := Complex.mul_conj (V i j)
  rw [hConj] at h
  calc
    _ = ((Real.exp (-x i):ℂ)*(Real.exp (-x j):ℂ))*(V i j*V j i) := by ring
    _ = _ := by rw [h,← Complex.ofReal_mul,← Complex.ofReal_mul,← Real.exp_add,sub_eq_add_neg]

def crossoverConeSpectralTangent {I : Type*} [DecidableEq I] [Fintype I]
    (x u : I→ℝ) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i ↦ ((Real.exp (x i)*u i:ℝ):ℂ)) +
    (A*crossoverConeSpectralPoint x-crossoverConeSpectralPoint x*A)

private theorem exp_gap_square_eq_sinh (a b : ℝ) :
    Real.exp (-a-b)*(Real.exp b-Real.exp a)^2=4*(Real.sinh ((b-a)/2))^2 := by
  have h : Real.exp b-Real.exp a=Real.exp ((a+b)/2)*(2*Real.sinh ((b-a)/2)) := by
    rw [Real.sinh_eq,show 2*((Real.exp ((b-a)/2)-Real.exp (-((b-a)/2)))/2)=
      Real.exp ((b-a)/2)-Real.exp (-((b-a)/2)) by ring,mul_sub,← Real.exp_add,← Real.exp_add]
    rw [show (a+b)/2+(b-a)/2=b by ring,show (a+b)/2+-((b-a)/2)=a by ring]
  rw [h,mul_pow,← mul_assoc,← Real.exp_nat_mul,← Real.exp_add,
    show -a-b+((2:ℕ):ℝ)*((a+b)/2)=0 by norm_num; ring,Real.exp_zero,one_mul]
  ring

set_option maxHeartbeats 9200000 in
theorem trace_crossoverConeSpectralTangent_metric {I : Type*} [DecidableEq I] [Fintype I]
    (x u : I→ℝ) (A : Matrix I I ℂ) (hA : Aᴴ=-A) :
    let P := crossoverConeSpectralPoint x
    let V := crossoverConeSpectralTangent x u A
    trace ((P⁻¹*V)*(P⁻¹*V)) =
      ((∑ i,(u i)^2)+(∑ i,∑ j,4*(Real.sinh ((x j-x i)/2))^2*Complex.normSq (A i j)):ℝ) := by
  intro P V
  have hP : Pᴴ=P := by
    unfold P crossoverConeSpectralPoint
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hD : (Matrix.diagonal fun i ↦ ((Real.exp (x i)*u i:ℝ):ℂ))ᴴ =
      Matrix.diagonal (fun i ↦ ((Real.exp (x i)*u i:ℝ):ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hV : V.IsHermitian := by
    change (Matrix.diagonal (fun i ↦ ((Real.exp (x i)*u i:ℝ):ℂ))+(A*P-P*A))ᴴ=_
    rw [Matrix.conjTranspose_add,hD,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul,hA,hP]
    change _=Matrix.diagonal (fun i ↦ ((Real.exp (x i)*u i:ℝ):ℂ))+(A*P-P*A)
    noncomm_ring
  have hElt (i j : I) : V i j=(if i=j then ((Real.exp (x i)*u i:ℝ):ℂ) else 0)+
      ((Real.exp (x j)-Real.exp (x i):ℝ):ℂ)*A i j := by
    change (Matrix.diagonal (fun i ↦ ((Real.exp (x i)*u i:ℝ):ℂ))+(A*P-P*A)) i j=_
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.diagonal_apply,P,crossoverConeSpectralPoint,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
    congr 1
    ring
  have hTerm (i j : I) : Real.exp (-x i-x j)*Complex.normSq (V i j)=
      (if i=j then (u i)^2 else 0)+4*(Real.sinh ((x j-x i)/2))^2*Complex.normSq (A i j) := by
    rw [hElt]
    by_cases hij : i=j
    · subst j
      simp only [ite_true,sub_self,zero_div,Real.sinh_zero,zero_pow (by decide : (2:ℕ)≠0),
        Complex.ofReal_zero,zero_mul,mul_zero,add_zero,Complex.normSq_ofReal]
      calc
        _ = (Real.exp (-x i-x i)*Real.exp (x i)*Real.exp (x i))*(u i)^2 := by ring
        _ = _ := by
          rw [← Real.exp_add,← Real.exp_add,show -x i-x i+x i+x i=0 by ring,Real.exp_zero,one_mul]
    · simp only [ite_eq_right hij,zero_add,Complex.normSq_mul,Complex.normSq_ofReal]
      rw [← mul_assoc,← pow_two,exp_gap_square_eq_sinh]
  rw [trace_crossoverConeSpectralMetric x V hV]
  apply congrArg Complex.ofReal
  simp only [hTerm,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end NHBandPoisson
