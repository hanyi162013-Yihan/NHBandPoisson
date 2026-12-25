module

public import NHBandPoisson.CrossoverArcCausalTraceFormula

/-! The finite forward transfer has an exact endpoint trace relation
and a product formula for its determinant defect. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def crossoverArcEulerTransfer (r s δ : ℂ) (p q : ℕ→ℂ) : ℕ→M
  | 0 => 1
  | n+1 =>
    (1+δ • (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p n,q n]))*
      crossoverArcEulerTransfer r s δ p q n

def crossoverArcEulerReadout (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) : M :=
  δ • ∑ j ∈ Finset.range n, Matrix.diagonal ![p j,q j]*crossoverArcEulerTransfer r s δ p q j

theorem crossoverArcEulerTransfer_eq_add_readout (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    crossoverArcEulerTransfer r s δ p q n=1+
      crossoverArcBipartiteCoupling r s*crossoverArcEulerReadout r s δ p q n := by
  induction n with
  | zero => simp [crossoverArcEulerTransfer,crossoverArcEulerReadout]
  | succ n ih =>
    let A := crossoverArcBipartiteCoupling r s
    let Y := crossoverArcEulerTransfer r s δ p q
    let E (j : ℕ) : M := Matrix.diagonal ![p j,q j]
    change (1+δ • (A*E n))*Y n=1+A*(δ • ∑ j ∈ Finset.range (n+1),E j*Y j)
    rw [Finset.sum_range_succ,smul_add,Matrix.mul_add,← add_assoc]
    change (1+δ • (A*E n))*Y n=(1+A*crossoverArcEulerReadout r s δ p q n)+
      A*(δ • (E n*Y n))
    rw [← ih,Matrix.add_mul,one_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

theorem crossoverArcEulerReadout_det_trace_balance (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    r*s*(crossoverArcEulerReadout r s δ p q n).det=
      (crossoverArcEulerTransfer r s δ p q n).trace-
        (crossoverArcEulerTransfer r s δ p q n).det-1 := by
  apply crossoverArcBipartiteResponse_det_trace_balance
  rw [crossoverArcEulerTransfer_eq_add_readout]
  abel

theorem det_crossoverArcEulerFactor (r s δ a b : ℂ) :
    (1+δ • (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![a,b])).det=
      1-δ^2*r*s*a*b := by
  have h : crossoverArcBipartiteCoupling r s*Matrix.diagonal ![a,b]=
      crossoverArcBipartiteCoupling (r*b) (s*a) := by
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling]
  rw [h,Matrix.det_fin_two]
  simp [crossoverArcBipartiteCoupling,Matrix.add_apply,smul_eq_mul]
  ring

theorem det_crossoverArcEulerTransfer (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    (crossoverArcEulerTransfer r s δ p q n).det =
      ∏ j ∈ Finset.range n, (1-δ^2*r*s*p j*q j) := by
  induction n with
  | zero => simp [crossoverArcEulerTransfer]
  | succ n ih =>
    rw [crossoverArcEulerTransfer,Matrix.det_mul,det_crossoverArcEulerFactor,ih,
      Finset.prod_range_succ,mul_comm]

end NHBandPoisson
