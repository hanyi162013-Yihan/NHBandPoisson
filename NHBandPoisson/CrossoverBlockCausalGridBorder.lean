module

public import NHBandPoisson.CrossoverArcCausalGridStack

/-! Discrete elimination of a fixed-rank causal block kernel produces
the Euler transfer and the weighted response in its normal border. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {r : ℕ}
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "I[" n "]" => (Fin n ×ₗ Fin r)

def crossoverBlockEuler {A : Type*} [One A] [Add A] [Mul A] (L : ℕ→A) : ℕ→A
  | 0 => 1
  | j+1 => (1+L j)*crossoverBlockEuler L j

theorem crossoverBlockEuler_eq_sum (L : ℕ→M) (n : ℕ) :
    crossoverBlockEuler L n=1+∑ j ∈ Finset.range n,L j*crossoverBlockEuler L j := by
  induction n with
  | zero => simp [crossoverBlockEuler]
  | succ n hn =>
    rw [crossoverBlockEuler,Matrix.add_mul,Matrix.one_mul,Finset.sum_range_succ,← add_assoc,← hn]

def crossoverBlockEulerBorder (L E : ℕ→M) (n : ℕ) :
    Matrix (I[n]⊕Fin r) (I[n]⊕Fin r) ℂ :=
  Matrix.fromBlocks (1+crossoverArcCausalGridKernel n L)
    (crossoverArcCausalGridStack n (fun _ ↦ 1)) (crossoverArcCausalGridOutput n E) 0

theorem det_crossoverBlockEulerBorder (L E : ℕ→M) (n : ℕ) :
    (crossoverBlockEulerBorder L E n).det=
      (∑ j ∈ Finset.range n,E j*crossoverBlockEuler L j).det := by
  let K := crossoverArcCausalGridKernel n L
  let D := crossoverArcCausalGridStack n (fun _ ↦ (1:M))
  let Z := crossoverArcCausalGridOutput n E
  let Y := crossoverBlockEuler L
  let X := crossoverArcCausalGridStack n Y
  have hD : (1+K)*X=D := by
    ext i a
    change ((1+K)*X : Matrix I[n] (Fin r) ℂ) i a=(1:M) (ofLex i).2 a
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,
      show (K*X : Matrix I[n] (Fin r) ℂ) i a=
          -((∑ j ∈ Finset.range (ofLex i).1.val,L j*Y j) (ofLex i).2 a) from
        crossoverArcCausalGridKernel_mul_stack L Y i a]
    change Y (ofLex i).1.val (ofLex i).2 a+
      -((∑ j ∈ Finset.range (ofLex i).1.val,L j*Y j) (ofLex i).2 a)=_
    rw [show Y (ofLex i).1.val=(1:M)+∑ j ∈ Finset.range (ofLex i).1.val,L j*Y j from
      crossoverBlockEuler_eq_sum L _,Matrix.add_apply,add_neg_cancel_right]
  have hU : IsUnit ((1+K).det) := by
    rw [show (1+K).det=1 from det_one_add_crossoverArcCausalGridKernel n L]
    exact isUnit_one
  have hX : (1+K)⁻¹*D=X := by
    rw [← hD]
    exact Matrix.nonsing_inv_mul_cancel_left (1+K) X hU
  change (Matrix.fromBlocks (1+K) D Z 0).det=_
  rw [crossoverCausalBorder_det K D Z (crossoverArcCausalGridKernel_strict L),
    Matrix.mul_assoc,hX]
  exact congrArg Matrix.det (crossoverArcCausalGridOutput_mul_stack n E Y)

end NHBandPoisson
