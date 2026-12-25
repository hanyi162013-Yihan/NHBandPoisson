module

public import NHBandPoisson.CrossoverScalarCubic
public import NHBandPoisson.CrossoverRankOneAngularPenalty
public import NHBandPoisson.GinibreAngularLogExpansion

/-! The exact rank-one angular action has the scalar quadratic
reference and the imaginary cubic of Section 16. -/

@[expose] public noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

def crossoverScalarActionQuadratic (q p x : ℝ) : ℝ :=
  (2-q)/18*(p^2+x^2)+(1-2*q)/9*p*x

theorem sum_crossoverScalarActionQuadratic (q : ℝ) {l : ℕ} (y : Fin l → ℝ) :
    (∑ i, crossoverScalarActionQuadratic q (y ((finRotate l).symm i)) (y i))=
      quadraticRingEnergy q y := by
  rw [quadraticRingEnergy_eq]
  have hPair (p x : ℝ) : crossoverScalarActionQuadratic q p x=
      (1-q)/6*(p^2+x^2)+(2*q-1)/18*(x-p)^2 := by
    unfold crossoverScalarActionQuadratic
    ring
  simp_rw [hPair,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate l).symm (fun i ↦ (y i)^2)]
  ring

theorem crossoverScalarActionQuadratic_winding (q : ℝ) {l : ℕ} (hl : 0<l)
    (y : Fin l → ℝ) (hy : ∑ i, y i=0) (m : ℤ) (W : ℝ) :
    let d := 2*Real.pi*(m:ℝ)/l
    W*(∑ i, crossoverScalarActionQuadratic q (y ((finRotate l).symm i)+d) (y i+d))=
      W*quadraticRingEnergy q y + ((1-q)*W/(3*l))*(2*Real.pi*(m:ℝ))^2 := by
  intro d
  have hShift := sum_crossoverScalarActionQuadratic q (fun i : Fin l ↦ y i+d)
  rw [hShift]
  simp only [quadraticRingEnergy_eq]
  have hSq : (∑ i, (y i+d)^2)=(∑ i, (y i)^2)+(l:ℝ)*d^2 := by
    have hTerm (i : Fin l) : (y i+d)^2=(y i)^2+(2*d)*y i+d^2 := by ring
    simp_rw [hTerm,Finset.sum_add_distrib]
    rw [← Finset.mul_sum,hy,mul_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [add_sub_add_right_eq_sub,hSq]
  unfold d
  have hL : (l:ℝ)≠0 := Nat.cast_ne_zero.mpr hl.ne'
  field_simp [hL]
  ring

theorem ginibreMatrixExponential_smul_one_finOne (s : ℂ) :
    ginibreMatrixExponential (s • (1:M))=(Complex.exp s) • (1:M) := by
  have hMat : HasSum (fun n : ℕ ↦ ((n.factorial:ℝ)⁻¹) • (s • (1:M))^n)
      (ginibreMatrixExponential (s • (1:M))) := exp_series_hasSum_exp' (𝕂:=ℝ) _
  have hScalar : HasSum (fun n : ℕ ↦ ((n.factorial:ℝ)⁻¹) • s^n) (Complex.exp s) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact exp_series_hasSum_exp' (𝕂:=ℝ) s
  let f : ℂ →L[ℂ] M := (ContinuousLinearMap.id ℂ ℂ).smulRight (1:M)
  have h := f.hasSum hScalar
  have hf (t : ℂ) : f t=t • (1:M) := rfl
  simp only [hf,smul_pow,one_pow,smul_assoc] at h hMat
  exact hMat.unique h

theorem ginibreMatrix_inv_smul_one_finOne (s : ℂ) :
    (s • (1:M))⁻¹=s⁻¹ • (1:M) := by
  by_cases hs : s=0
  · simp [hs]
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ hs,one_smul]

private theorem scalar_angular_deviation (p x : ℝ) :
    (1:M)+ginibreAngularExponentialDeviation ((p:ℂ) • (1:M)) ((x:ℂ) • (1:M))=
      crossoverRankOneAngularFactor p x • (1:M) := by
  unfold ginibreAngularExponentialDeviation crossoverRankOneAngularFactor
  rw [smul_smul,smul_smul,ginibreMatrixExponential_smul_one_finOne,ginibreMatrixExponential_smul_one_finOne]
  ext i j
  simp only [Subsingleton.elim i j,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq, mul_one]
  rw [mul_comm Complex.I (p:ℂ),mul_comm (-Complex.I) (x:ℂ),mul_neg]
  ring

set_option maxHeartbeats 2500000 in
theorem exists_crossoverRankOneAngularAction_cubic_bound :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ {r : ℝ}, 0≤r → r≤δ →
      ∀ {p x : ℝ}, |p|≤r → |x|≤r → ∀ {q : ℝ}, 0≤q → q≤1 →
      let T := crossoverRankOneAngularFactor p x
      ‖Complex.log T+(q:ℂ)*(T⁻¹-1)-
        (Complex.I*((1-q)*(p-x)/3:ℝ)-crossoverScalarActionQuadratic q p x+
          Complex.I*(crossoverScalarActionCubic q p x:ℂ))‖≤C*r^4 := by
  obtain ⟨δ,hδ,C,hC,H⟩ := exists_norm_ginibreAngularLogExpansion_le (k:=1) (by decide)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro r hr hd p x hp hx q hq hq' T
  let X := (p:ℂ) • (1:M)
  let Y := (x:ℂ) • (1:M)
  have hX : ginibreMatrixOperatorNorm X≤r := by
    simpa only [X,ginibreMatrixOperatorNorm,norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one] using hp
  have hY : ginibreMatrixOperatorNorm Y≤r := by
    simpa only [Y,ginibreMatrixOperatorNorm,norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one] using hx
  have h := H X Y r hr hd hX hY q hq hq'
  dsimp only at h
  change ‖Complex.log ((1:M)+ginibreAngularExponentialDeviation X Y).det+
    (q:ℂ)*((((1:M)+ginibreAngularExponentialDeviation X Y)⁻¹-1).trace)-
    (ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+ginibreAngularLogCubic q X Y)‖≤_ at h
  rw [show (1:M)+ginibreAngularExponentialDeviation X Y=T • (1:M) from scalar_angular_deviation p x,
    ginibreMatrix_inv_smul_one_finOne,Matrix.det_fin_one,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one] at h
  have hL : ginibreAngularLogLinear q X Y=Complex.I*((1-q)*(p-x)/3:ℝ) := by
    rw [ginibreAngularLogLinear_eq]
    simp only [X,Y,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one]
    push_cast
    ring
  have hQ : ginibreAngularLogQuadratic q X Y= -(crossoverScalarActionQuadratic q p x:ℂ) := by
    rw [ginibreAngularLogQuadratic_eq]
    simp only [X,Y,smul_pow,Matrix.mul_smul,one_pow,smul_smul,
      Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one]
    unfold crossoverScalarActionQuadratic
    push_cast
    ring
  have hCubic : ginibreAngularLogCubic q X Y=Complex.I*(crossoverScalarActionCubic q p x:ℂ) := by
    unfold ginibreAngularLogCubic ginibreAngularDevLinear ginibreAngularDevQuadratic ginibreAngularDevCubic
      crossoverScalarActionCubic
    simp only [X,Y,← sub_smul,← add_smul,smul_pow,one_pow,smul_smul,Matrix.mul_smul,
      Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one]
    push_cast
    have hI : Complex.I^3= -Complex.I := by rw [pow_succ,pow_two,Complex.I_mul_I,neg_one_mul]
    ring_nf
    rw [hI]
    ring
  rw [hL,hQ,hCubic,← sub_eq_add_neg] at h
  exact h

end NHBandPoisson
