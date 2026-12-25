module

public import NHBandPoisson.CrossoverArcBridgeMeshBorderZero

/-! Inversely scaling the two fields leaves their bordered determinant
unchanged, including at the uncoupled endpoint. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

private theorem crossoverArcFieldGauge_inverse (c : ℂ) (hc : c≠0) :
    (Matrix.diagonal ![c,1]:M)*Matrix.diagonal ![c⁻¹,1]=1 := by
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [hc]

theorem crossoverArcEulerTransfer_fieldGauge (r s δ c : ℂ) (hc : c≠0)
    (p q : ℕ→ℂ) (n : ℕ) :
    crossoverArcEulerTransfer r s δ (fun j ↦ c*p j) (fun j ↦ c⁻¹*q j) n=
      Matrix.diagonal ![c⁻¹,1]*crossoverArcEulerTransfer r s δ p q n*
        Matrix.diagonal ![c,1] := by
  let D : M := Matrix.diagonal ![c,1]
  let I : M := Matrix.diagonal ![c⁻¹,1]
  have hDI : D*I=1 := crossoverArcFieldGauge_inverse c hc
  have hID : I*D=1 := by
    simpa only [inv_inv] using crossoverArcFieldGauge_inverse c⁻¹ (inv_ne_zero hc)
  let A (j : ℕ) : M := 1+δ • (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p j,q j])
  have hStep (j : ℕ) : 1+δ • (crossoverArcBipartiteCoupling r s*
      Matrix.diagonal ![c*p j,c⁻¹*q j])=I*A j*D := by
    ext a b
    dsimp only [I,A,D]
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fin_cases a <;> fin_cases b <;>
      simp [crossoverArcBipartiteCoupling,hc] <;> ring
  change crossoverArcEulerTransfer r s δ (fun j ↦ c*p j) (fun j ↦ c⁻¹*q j) n=
    I*crossoverArcEulerTransfer r s δ p q n*D
  induction n with
  | zero => simpa only [crossoverArcEulerTransfer,mul_one] using hID.symm
  | succ n ih =>
    rw [crossoverArcEulerTransfer,hStep,ih,crossoverArcEulerTransfer]
    change (I*A n*D)*(I*crossoverArcEulerTransfer r s δ p q n*D)=
      I*(A n*crossoverArcEulerTransfer r s δ p q n)*D
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc D I,hDI,one_mul]

theorem det_crossoverArcEulerCausalBorder_fieldGauge (r s δ c : ℂ) (hc : c≠0)
    (p q : ℕ→ℂ) (n : ℕ) (hCouple : r*s≠0 ∨ (r=0 ∧ s=0)) :
    (crossoverArcEulerCausalBorder r s δ (fun j ↦ c*p j) (fun j ↦ c⁻¹*q j) n).det=
      (crossoverArcEulerCausalBorder r s δ p q n).det := by
  rcases hCouple with hrs | ⟨rfl,rfl⟩
  · simp only [det_crossoverArcEulerCausalBorder]
    apply mul_left_cancel₀ hrs
    simp only [crossoverArcEulerReadout_det_trace_balance]
    rw [crossoverArcEulerTransfer_fieldGauge r s δ c hc]
    let D : M := Matrix.diagonal ![c,1]
    let I : M := Matrix.diagonal ![c⁻¹,1]
    let Y := crossoverArcEulerTransfer r s δ p q n
    have hDI : D*I=1 := crossoverArcFieldGauge_inverse c hc
    change (I*Y*D).trace-(I*Y*D).det-1=Y.trace-Y.det-1
    have hTr : (I*Y*D).trace=Y.trace := by
      rw [Matrix.trace_mul_comm (I*Y) D,← Matrix.mul_assoc,hDI,one_mul]
    have hDet : (I*Y*D).det=Y.det := by
      rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ D.det,← mul_assoc D.det I.det,
        ← Matrix.det_mul,hDI,Matrix.det_one,one_mul]
    rw [hTr,hDet]
  · simp only [det_crossoverArcEulerCausalBorder_zero,← Finset.mul_sum]
    calc
      _ = (c*c⁻¹)*((δ*∑ j ∈ Finset.range n,p j)*(δ*∑ j ∈ Finset.range n,q j)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hc,one_mul]

end NHBandPoisson
