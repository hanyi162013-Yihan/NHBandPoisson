module

public import NHBandPoisson.CrossoverScalarAngularAction
public import NHBandPoisson.CrossoverScalarFrameLimit

/-! The real positive action and the complex angular action are
two scalar substitutions into the same analytic expansion. -/

@[expose] public noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

private theorem crossoverPositiveScalarExponentialDeviation (p x : ℝ) :
    (1:M)+ginibreAngularExponentialDeviation
      ((Complex.I*(p:ℂ)) • (1:M)) ((Complex.I*(x:ℂ)) • (1:M)) =
      ((neighborhoodRatio p x/3:ℝ):ℂ) • (1:M) := by
  unfold ginibreAngularExponentialDeviation
  rw [smul_smul,smul_smul,ginibreMatrixExponential_smul_one_finOne,
    ginibreMatrixExponential_smul_one_finOne]
  have hp : Complex.I*(Complex.I*(p:ℂ)) = -(p:ℂ) := by
    rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
  have hx : -Complex.I*(Complex.I*(x:ℂ)) = (x:ℂ) := by
    rw [neg_mul,← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_neg]
  rw [hp,hx]
  ext i j
  simp only [Subsingleton.elim i j,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq,mul_one,neighborhoodRatio,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_exp,Complex.ofReal_neg]
  ring

set_option maxHeartbeats 2500000 in
theorem exists_crossoverPositiveScalarAction_cubic_bound :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ {r : ℝ}, 0≤r → r≤δ →
      ∀ {p x : ℝ}, |p|≤r → |x|≤r → ∀ {q : ℝ}, 0≤q → q≤1 →
        |crossoverScalarFrameStepEnergy q p x-
          (crossoverScalarActionQuadratic q p x+crossoverScalarActionCubic q p x)|≤C*r^4 := by
  obtain ⟨δ,hδ,C,hC,H⟩ := exists_norm_ginibreAngularLogExpansion_le (k:=1) (by decide)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro r hr hd p x hp hx q hq hq'
  let X := (Complex.I*(p:ℂ)) • (1:M)
  let Y := (Complex.I*(x:ℂ)) • (1:M)
  let T := neighborhoodRatio p x/3
  have hTp : 0<T := div_pos (neighborhoodRatio_pos p x) (by norm_num)
  have hX : ginibreMatrixOperatorNorm X≤r := by
    simpa only [X,ginibreMatrixOperatorNorm,norm_smul,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,norm_one,mul_one,one_mul] using hp
  have hY : ginibreMatrixOperatorNorm Y≤r := by
    simpa only [Y,ginibreMatrixOperatorNorm,norm_smul,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,norm_one,mul_one,one_mul] using hx
  have h := H X Y r hr hd hX hY q hq hq'
  dsimp only at h
  change ‖Complex.log ((1:M)+ginibreAngularExponentialDeviation X Y).det+
    (q:ℂ)*((((1:M)+ginibreAngularExponentialDeviation X Y)⁻¹-1).trace)-
    (ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+ginibreAngularLogCubic q X Y)‖≤_ at h
  rw [show (1:M)+ginibreAngularExponentialDeviation X Y=(T:ℂ) • (1:M) from
      crossoverPositiveScalarExponentialDeviation p x,
    ginibreMatrix_inv_smul_one_finOne,Matrix.det_fin_one,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
    Nat.cast_one,smul_eq_mul,mul_one] at h
  have hL : ginibreAngularLogLinear q X Y=(((1-q)*(x-p)/3:ℝ):ℂ) := by
    rw [ginibreAngularLogLinear_eq]
    simp only [X,Y,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one]
    push_cast
    ring_nf
    rw [show Complex.I^2=-(1:ℂ) by exact Complex.I_sq]
    ring
  have hQ : ginibreAngularLogQuadratic q X Y=(crossoverScalarActionQuadratic q p x:ℂ) := by
    rw [ginibreAngularLogQuadratic_eq]
    simp only [X,Y,smul_pow,Matrix.mul_smul,one_pow,smul_smul,Matrix.trace_smul,Matrix.trace_one,
      Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one]
    unfold crossoverScalarActionQuadratic
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hCubic : ginibreAngularLogCubic q X Y=(crossoverScalarActionCubic q p x:ℂ) := by
    unfold ginibreAngularLogCubic ginibreAngularDevLinear ginibreAngularDevQuadratic ginibreAngularDevCubic
      crossoverScalarActionCubic
    simp only [X,Y,← sub_smul,← add_smul,smul_pow,one_pow,smul_smul,Matrix.mul_smul,
      Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one]
    push_cast
    have hI (j : ℕ) : Complex.I^(2*j)=(-1:ℂ)^j := by rw [pow_mul,Complex.I_sq]
    have hI₆ : Complex.I^6=-(1:ℂ) := (hI 3).trans (by norm_num)
    have hI₄ : Complex.I^4=(1:ℂ) := (hI 2).trans (by norm_num)
    ring_nf
    rw [hI₆,hI₄]
    ring
  have hAction : Complex.log (T:ℂ)+(q:ℂ)*((T:ℂ)⁻¹-1)=(localEnergy q p x:ℂ) := by
    rw [← Complex.ofReal_log hTp.le,← Complex.ofReal_inv,← Complex.ofReal_one,
      ← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_add]
    congr 1
    simp only [localEnergy,ratioEnergy,T,inv_div]
  rw [hL,hQ,hCubic,hAction,← Complex.ofReal_add,← Complex.ofReal_add,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  unfold crossoverScalarFrameStepEnergy
  rwa [show localEnergy q p x-((1-q)*(x-p)/3+crossoverScalarActionQuadratic q p x+
    crossoverScalarActionCubic q p x) = localEnergy q p x-(1-q)*(x-p)/3-
    (crossoverScalarActionQuadratic q p x+crossoverScalarActionCubic q p x) by ring] at h

end NHBandPoisson
