module

public import NHBandPoisson.GinibreAngularBCHTrace

/-! The quartic term of the squared Hermitian product logarithm is
minus one twelfth of the squared commutator. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverAngularBCHCubicTerm (X Y : M) : M :=
  let K := X*Y-Y*X
  (-(1/12):ℂ) • (X*K-K*X-(Y*K-K*Y))

private theorem trace_mul_sub_commute_cyclic (A B C : M) :
    (A*(B*C-C*B)).trace=((A*B-B*A)*C).trace := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,
    ← Matrix.mul_assoc A B C,Matrix.trace_mul_comm A (C*B),Matrix.mul_assoc C B A,
    Matrix.trace_mul_comm C (B*A)]

theorem trace_crossoverAngularBCHCubicTerm (X Y : M) :
    ((X+Y)*crossoverAngularBCHCubicTerm X Y).trace =
      (1/6:ℂ)*(((X*Y-Y*X)^2).trace) := by
  let K := X*Y-Y*X
  have hX : (X+Y)*X-X*(X+Y)= -K := by dsimp only [K]; noncomm_ring
  have hY : (X+Y)*Y-Y*(X+Y)= K := by dsimp only [K]; noncomm_ring
  change ((X+Y)*((-(1/12):ℂ) • (X*K-K*X-(Y*K-K*Y)))).trace=(1/6:ℂ)*(K^2).trace
  rw [Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sub,Matrix.trace_sub,
    trace_mul_sub_commute_cyclic (X+Y) X K,trace_mul_sub_commute_cyclic (X+Y) Y K,hX,hY,
    Matrix.neg_mul,Matrix.trace_neg,← pow_two,smul_eq_mul]
  ring

private theorem trace_ginibreAngularBCHCommutator_sq (X Y : M) :
    ((ginibreAngularBCHCommutator X Y)^2).trace =
      -(1/4:ℂ)*(((X*Y-Y*X)^2).trace) := by
  rw [ginibreAngularBCHCommutator,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.trace_smul,smul_eq_mul,← pow_two (X*Y-Y*X)]
  have h : Complex.I/2*(Complex.I/2) = -(1/4:ℂ) := by
    rw [div_mul_div_comm,Complex.I_mul_I]
    norm_num
  rw [h]

theorem trace_crossoverAngularBCH_quartic (X Y : M) :
    let S := X+Y
    let B := ginibreAngularBCHCommutator X Y
    let C := crossoverAngularBCHCubicTerm X Y
    (B^2+S*C+C*S).trace=(1/12:ℂ)*(((X*Y-Y*X)^2).trace) := by
  intro S B C
  rw [Matrix.trace_add,Matrix.trace_add,Matrix.trace_mul_comm C S]
  change ((ginibreAngularBCHCommutator X Y)^2).trace+
    ((X+Y)*crossoverAngularBCHCubicTerm X Y).trace+
    ((X+Y)*crossoverAngularBCHCubicTerm X Y).trace=_
  rw [trace_ginibreAngularBCHCommutator_sq,trace_crossoverAngularBCHCubicTerm]
  ring

theorem re_trace_crossoverAngularBCH_quartic (X Y : M)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    let S := X+Y
    let B := ginibreAngularBCHCommutator X Y
    let C := crossoverAngularBCHCubicTerm X Y
    (B^2+S*C+C*S).trace.re=-(ginibreHilbertSchmidtSq (X*Y-Y*X))/12 := by
  intro S B C
  let K := X*Y-Y*X
  have hK : Kᴴ= -K := by
    dsimp only [K]
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hX.eq,hY.eq,neg_sub]
  have hSq : ginibreHilbertSchmidtSq K= -(K^2).trace.re := by
    rw [ginibreHilbertSchmidtSq,hK,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re,pow_two]
  rw [trace_crossoverAngularBCH_quartic X Y]
  change ((1/12:ℂ)*(K^2).trace).re= -ginibreHilbertSchmidtSq K/12
  rw [hSq]
  have hC : (1/12:ℂ)=((1/12:ℝ):ℂ) := by norm_num
  rw [hC,Complex.re_ofReal_mul]
  ring

end NHBandPoisson
