module

public import NHBandPoisson.GinibreSpecialDeterminantBounds
public import NHBandPoisson.GinibreDeterminantTraceBound
public import NHBandPoisson.CrossoverSchurPinWick

/-! A Hilbert–Schmidt majorant controls the full pencil by an exponential
linear in the pin radius. It is valid at every radius and does not lose
an additional Gaussian quadratic in the radius. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverSchurPinHS (A : M) := Real.sqrt (ginibreComplexFrobeniusSq A)

open scoped Matrix.Norms.Frobenius in
private theorem pinHS_eq_norm (A : M) : crossoverSchurPinHS A = ‖A‖ := by
  rw [crossoverSchurPinHS,ginibreComplexFrobeniusSq,Matrix.frobenius_norm_def,Real.sqrt_eq_rpow,Finset.sum_comm]
  norm_num

private theorem pinHS_one : crossoverSchurPinHS (1:M) = Real.sqrt (Fintype.card I:ℝ) := by
  simp [crossoverSchurPinHS,ginibreComplexFrobeniusSq_eq_trace_re]

open scoped Matrix.Norms.Frobenius in
private theorem pinHS_add (A B : M) : crossoverSchurPinHS (A+B) ≤ crossoverSchurPinHS A + crossoverSchurPinHS B := by
  simp only [pinHS_eq_norm]
  exact norm_add_le _ _

open scoped Matrix.Norms.Frobenius in
private theorem pinHS_smul (z : ℂ) (A : M) : crossoverSchurPinHS (z • A) = ‖z‖*crossoverSchurPinHS A := by
  simp only [pinHS_eq_norm,norm_smul]

open scoped Matrix.Norms.L2Operator in
theorem crossoverSchurPinHS_mul_le (A B : M) :
    crossoverSchurPinHS (A*B) ≤ ‖A‖ * crossoverSchurPinHS B := by
  unfold crossoverSchurPinHS
  rw [← Real.sqrt_sq (norm_nonneg A),← Real.sqrt_mul (sq_nonneg ‖A‖)]
  exact Real.sqrt_le_sqrt (ginibreComplexFrobeniusSq_mul_le A B)

/-- A base of normalized Hilbert–Schmidt norm at most one admits an
exponential perturbation bound, even when its determinant vanishes. -/
theorem norm_det_add_le_exp_crossoverSchurPinHS_of_normalizedBase (A K : M)
    (hA : crossoverSchurPinHS A ≤ Real.sqrt (Fintype.card I:ℝ)) :
    ‖(A+K).det‖ ≤ Real.exp (Real.sqrt (Fintype.card I:ℝ)*crossoverSchurPinHS K) := by
  classical
  by_cases h : 0 < Fintype.card I
  · let n := Fintype.card I
    let a := Real.sqrt (n:ℝ)
    let b := crossoverSchurPinHS K
    have hn : 0 < (n:ℝ) := by exact_mod_cast h
    have ha : 0 < a := Real.sqrt_pos.mpr hn
    have haa : a^2 = (n:ℝ) := Real.sq_sqrt hn.le
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hs : crossoverSchurPinHS (A+K) ≤ a+b := (pinHS_add A K).trans (add_le_add hA le_rfl)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    have hmean : (((A+K)ᴴ * (A+K)).trace.re / n) ≤ (1+b/a)^2 := by
      rw [← ginibreComplexFrobeniusSq_eq_trace_re]
      rw [Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)] at hsq
      have heq : (1+b/a)^2 * (n:ℝ) = (a+b)^2 := by rw [← haa]; field_simp
      exact (div_le_iff₀ hn).mpr (hsq.trans_eq heq.symm)
    have h₁ := (norm_det_sq_le_meanGramTrace_pow (A+K) h).trans
      (pow_le_pow_left₀ (div_nonneg (by rw [← ginibreComplexFrobeniusSq_eq_trace_re]; exact ginibreComplexFrobeniusSq_nonneg _) hn.le) hmean n)
    rw [← pow_mul,Nat.mul_comm 2,pow_mul] at h₁
    have hDet := (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (by positivity : 0 ≤ 1+b/a) n)).mp h₁
    have hExp : (1+b/a)^n ≤ Real.exp (a*b) := by
      calc
        _ ≤ (Real.exp (b/a))^n := pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (b/a)) _
        _ = _ := by rw [← Real.exp_nat_mul,← haa]; congr 1; field_simp
    exact hDet.trans hExp
  · have hc : Fintype.card I = 0 := by omega
    let : IsEmpty I := Fintype.card_eq_zero_iff.mp hc
    simp [Matrix.det_isEmpty]

/-- The determinant of a shifted identity has an exponential bound in
sqrt(dimension) times the Hilbert–Schmidt norm of the perturbation. -/
theorem norm_det_one_add_le_exp_crossoverSchurPinHS (K : M) :
    ‖((1:M)+K).det‖ ≤ Real.exp (Real.sqrt (Fintype.card I:ℝ)*crossoverSchurPinHS K) := by
  exact norm_det_add_le_exp_crossoverSchurPinHS_of_normalizedBase 1 K (le_of_eq pinHS_one)

open scoped Matrix.Norms.L2Operator in
theorem norm_det_crossoverSchurPinPencil_le (A B C : M) (hA : IsUnit A.det) (u : ℂ) :
    ‖(A+u • B+conj u • C).det‖ ≤ ‖A.det‖ *
      Real.exp ((Real.sqrt (Fintype.card I:ℝ)*‖A⁻¹‖*(crossoverSchurPinHS B+crossoverSchurPinHS C))*‖u‖) := by
  let K := u • (A⁻¹*B)+conj u • (A⁻¹*C)
  have hfac : A*((1:M)+K) = A+u • B+conj u • C := by
    dsimp only [K]
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hA,Matrix.one_mul,Matrix.one_mul]
    abel
  have hhs : crossoverSchurPinHS K ≤ ‖u‖*(‖A⁻¹‖*(crossoverSchurPinHS B+crossoverSchurPinHS C)) := by
    have h := pinHS_add (u • (A⁻¹*B)) (conj u • (A⁻¹*C))
    rw [pinHS_smul,pinHS_smul,Complex.norm_conj,← mul_add] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg u)
    rw [mul_add]
    exact add_le_add (crossoverSchurPinHS_mul_le _ _) (crossoverSchurPinHS_mul_le _ _)
  rw [← hfac,Matrix.det_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_det_one_add_le_exp_crossoverSchurPinHS K).trans
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hhs (Real.sqrt_nonneg _)
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
theorem norm_det_add_le_exp_crossoverSchurPinHS (A E : M) (hA : IsUnit A.det) :
    ‖(A+E).det‖ ≤ ‖A.det‖*Real.exp (Real.sqrt (Fintype.card I:ℝ)*‖A⁻¹‖*crossoverSchurPinHS E) := by
  have hf : A*(1+A⁻¹*E) = A+E := by rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hA,Matrix.one_mul]
  rw [← hf,Matrix.det_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_det_one_add_le_exp_crossoverSchurPinHS (A⁻¹*E)).trans
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (crossoverSchurPinHS_mul_le _ _) (Real.sqrt_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- An invertible left preconditioner may be used even when the actual
base matrix is singular. Its allowed residual has mean squared singular
value at most one. -/
theorem norm_det_add_le_exp_crossoverSchurPinHS_preconditioned (B A E : M) (hB : IsUnit B.det)
    (hA : crossoverSchurPinHS (B⁻¹*A) ≤ Real.sqrt (Fintype.card I:ℝ)) :
    ‖(A+E).det‖ ≤ ‖B.det‖*Real.exp (Real.sqrt (Fintype.card I:ℝ)*‖B⁻¹‖*crossoverSchurPinHS E) := by
  have hfac : B*(B⁻¹*A+B⁻¹*E)=A+E := by
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hB,
      Matrix.one_mul,Matrix.one_mul]
  rw [← hfac,Matrix.det_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_det_add_le_exp_crossoverSchurPinHS_of_normalizedBase _ _ hA).trans
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (crossoverSchurPinHS_mul_le _ _) (Real.sqrt_nonneg _)

end NHBandPoisson
