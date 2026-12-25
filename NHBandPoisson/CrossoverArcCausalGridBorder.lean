module

public import NHBandPoisson.CrossoverArcCausalGridStack

/-! The finite strictly causal bordered determinant is exactly the
determinant of the two-component Euler readout. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "I[" n "]" => (Fin n ×ₗ Fin 2)

theorem crossoverArcEulerTransfer_eq_sum_causal (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    crossoverArcEulerTransfer r s δ p q n=1+
      ∑ j ∈ Finset.range n, (δ • (crossoverArcBipartiteCoupling r s*
        Matrix.diagonal ![p j,q j]))*crossoverArcEulerTransfer r s δ p q j := by
  rw [crossoverArcEulerTransfer_eq_add_readout,crossoverArcEulerReadout]
  simp only [Matrix.mul_smul,Finset.mul_sum,Finset.smul_sum,Matrix.smul_mul,Matrix.mul_assoc]

def crossoverArcEulerCausalBorder (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    Matrix (I[n]⊕Fin 2) (I[n]⊕Fin 2) ℂ :=
  let L (j : ℕ) : M := δ • (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p j,q j])
  let E (j : ℕ) : M := δ • Matrix.diagonal ![p j,q j]
  Matrix.fromBlocks (1+crossoverArcCausalGridKernel n L)
    (crossoverArcCausalGridStack n (fun _ ↦ 1)) (crossoverArcCausalGridOutput n E) 0

theorem det_crossoverArcEulerCausalBorder (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    (crossoverArcEulerCausalBorder r s δ p q n).det=(crossoverArcEulerReadout r s δ p q n).det := by
  let A := crossoverArcBipartiteCoupling r s
  let L (j : ℕ) : M := δ • (A*Matrix.diagonal ![p j,q j])
  let E (j : ℕ) : M := δ • Matrix.diagonal ![p j,q j]
  let Y := crossoverArcEulerTransfer r s δ p q
  let K := crossoverArcCausalGridKernel n L
  let D := crossoverArcCausalGridStack n (fun _ ↦ (1:M))
  let O := crossoverArcCausalGridOutput n E
  let X := crossoverArcCausalGridStack n Y
  have hD : (1+K)*X=D := by
    ext i k
    change ((1+K)*X : Matrix I[n] (Fin 2) ℂ) i k=(1:M) (ofLex i).2 k
    have hKX : (K*X : Matrix I[n] (Fin 2) ℂ) i k=
        -((∑ j ∈ Finset.range (ofLex i).1.val,L j*Y j) (ofLex i).2 k) :=
      crossoverArcCausalGridKernel_mul_stack L Y i k
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,hKX]
    change Y (ofLex i).1.val (ofLex i).2 k+
      -((∑ j ∈ Finset.range (ofLex i).1.val,L j*Y j) (ofLex i).2 k)=_
    have h := congrArg (fun B : M ↦ B (ofLex i).2 k)
      (crossoverArcEulerTransfer_eq_sum_causal r s δ p q (ofLex i).1.val)
    change Y (ofLex i).1.val (ofLex i).2 k=(1:M) (ofLex i).2 k+
      (∑ j ∈ Finset.range (ofLex i).1.val,L j*Y j) (ofLex i).2 k at h
    rw [h]
    abel
  have hU : IsUnit ((1+K).det) := by
    change IsUnit (1+crossoverArcCausalGridKernel n L).det
    rw [det_one_add_crossoverArcCausalGridKernel]
    exact isUnit_one
  have hX : (1+K)⁻¹*D=X := by
    rw [← hD]
    exact Matrix.nonsing_inv_mul_cancel_left (1+K) X hU
  have hO : (-O)*X=crossoverArcEulerReadout r s δ p q n := by
    rw [crossoverArcCausalGridOutput_mul_stack n E Y,crossoverArcEulerReadout,Finset.smul_sum]
    simp only [E,Matrix.smul_mul]
    rfl
  change (Matrix.fromBlocks (1+K) D O 0).det=_
  rw [crossoverCausalBorder_det K D O (crossoverArcCausalGridKernel_strict L),
    Matrix.mul_assoc,hX,hO]

end NHBandPoisson
