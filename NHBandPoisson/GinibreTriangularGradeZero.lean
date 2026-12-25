module

public import NHBandPoisson.GinibreTriangularGaussianSandwich

/-! The near-flat quadratic bounds and the mixed source error give
an exact sandwich for the normalized grade-zero Schur integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "T" => FlagLowerEntry k

theorem ginibreSchurMixedCost_absorb {X E u : ℝ} (hX : 0 ≤ X) (_hu : 0 ≤ u)
    (hE : |E| ≤ u*Real.sqrt X) :
    3*X/4-u^2 ≤ X+E := by
  have h := (abs_le.mp hE).1
  have hY := sq_nonneg (Real.sqrt X/2-u)
  nlinarith only [h,hY,Real.sq_sqrt hX]

private theorem ginibreSchurMixedCost_small {X E u : ℝ} (hX : 0 ≤ X) (hu : 0 ≤ u)
    (hE : |E| ≤ u*Real.sqrt X) :
    (1-u/2)*X-u/2 ≤ X+E ∧ X+E ≤ (1+u/2)*X+u/2 := by
  have hS : Real.sqrt X ≤ (X+1)/2 := by
    nlinarith only [sq_nonneg (Real.sqrt X-1),Real.sq_sqrt hX]
  have hAbs : |E| ≤ u*((X+1)/2) := hE.trans (mul_le_mul_of_nonneg_left hS hu)
  obtain ⟨hl,hu⟩ := abs_le.mp hAbs
  constructor <;> nlinarith only [hl,hu]

theorem lintegral_ginibreSchurUpper_gradeZero_sandwich
    (z : F → ℂ) (X E : (T → ℂ) → ℝ) {N η u : ℝ} (hN : 0 < N)
    (hη : 0 ≤ η) (hη' : η < 1) (hu : 0 ≤ u) (hu' : u < 2)
    (hX : ∀ v, |X v - N*((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re| ≤
      η*N*((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re)
    (hE : ∀ v, |E v| ≤ u*Real.sqrt (X v)) :
    let cLower := (1-u/2)*(1-η)
    let cUpper := (1+u/2)*(1+η)
    let x := N*∑ j, ‖z j‖^2
    let Z := (ENNReal.ofReal (N/Real.pi))^(Fintype.card T)*
      ∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-(X v+E v)))
    ENNReal.ofReal (Real.exp (-cUpper*x-u/2))*(ENNReal.ofReal (cUpper⁻¹))^(Fintype.card T) ≤ Z ∧
      Z ≤ ENNReal.ofReal (Real.exp (-cLower*x+u/2))*(ENNReal.ofReal (cLower⁻¹))^(Fintype.card T) := by
  intro cLower cUpper x Z
  have hPLower : 0 < cLower := by
    unfold cLower
    exact mul_pos (by linarith) (sub_pos.mpr hη')
  have hPUpper : 0 < cUpper := by unfold cUpper; positivity
  let Q (v : T → ℂ) := ((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re
  have hQ (v : T → ℂ) : 0 ≤ Q v := by
    unfold Q
    rw [trace_re_ginibreUpperOfSpectral_energy]
    positivity
  have hCost (v : T → ℂ) : cLower*N*Q v-u/2 ≤ X v+E v ∧ X v+E v ≤ cUpper*N*Q v+u/2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hX v)
    change -(η*N*Q v) ≤ X v - N*Q v at hl
    change X v - N*Q v ≤ η*N*Q v at hr
    have hLow : (1-η)*N*Q v ≤ X v := by linarith only [hl,mul_assoc η N (Q v)]
    have hHigh : X v ≤ (1+η)*N*Q v := by linarith only [hr,mul_assoc η N (Q v)]
    have hX₀ : 0 ≤ X v := (mul_nonneg (mul_nonneg (sub_nonneg.mpr hη'.le) hN.le) (hQ v)).trans hLow
    obtain ⟨h₁,h₂⟩ := ginibreSchurMixedCost_small hX₀ hu (hE v)
    constructor
    · have h := mul_le_mul_of_nonneg_left hLow (by linarith : 0 ≤ 1-u/2)
      unfold cLower
      nlinarith only [h,h₁]
    · have h := mul_le_mul_of_nonneg_left hHigh (by positivity : 0 ≤ 1+u/2)
      unfold cUpper
      nlinarith only [h,h₂]
  have hNorm (c : ℝ) (hc : 0 < c) :
      (ENNReal.ofReal (N/Real.pi))^(Fintype.card T)*
        (ENNReal.ofReal (Real.pi/(c*N)))^(Fintype.card T) =
      (ENNReal.ofReal (c⁻¹))^(Fintype.card T) := by
    rw [← mul_pow,← ENNReal.ofReal_mul (div_nonneg hN.le Real.pi_pos.le)]
    congr 2
    field_simp [hN.ne',hc.ne',Real.pi_ne_zero]
  have hLower :
      ENNReal.ofReal (Real.exp (-u/2))*(∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-(cUpper*N)*Q v))) ≤
        ∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-(X v+E v))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    linarith only [(hCost v).2,neg_mul (cUpper*N) (Q v)]
  have hUpper :
      (∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-(X v+E v)))) ≤
        ENNReal.ofReal (Real.exp (u/2))*(∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-(cLower*N)*Q v))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    linarith only [(hCost v).1,neg_mul (cLower*N) (Q v)]
  have hFlat (c : ℝ) (hc : 0 < c) (s : ℝ) :
      (ENNReal.ofReal (N/Real.pi))^(Fintype.card T) *
        (ENNReal.ofReal (Real.exp s)*(∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-(c*N)*Q v)))) =
      ENNReal.ofReal (Real.exp (-c*x+s))*(ENNReal.ofReal (c⁻¹))^(Fintype.card T) := by
    change _*(ENNReal.ofReal (Real.exp s)*(∫⁻ v : T → ℂ, ENNReal.ofReal
      (Real.exp (-(c*N)*((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re))))=_
    rw [lintegral_ginibreSchurUpper_flatGaussian z (mul_pos hc hN)]
    simp only [← mul_assoc]
    rw [mul_comm ((ENNReal.ofReal (N/Real.pi))^(Fintype.card T)) (ENNReal.ofReal (Real.exp s)),
      mul_assoc (ENNReal.ofReal (Real.exp s)),mul_comm ((ENNReal.ofReal (N/Real.pi))^(Fintype.card T)),
      ← mul_assoc,mul_assoc (ENNReal.ofReal (Real.exp s) * _),hNorm c hc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 3
    unfold x
    ring
  constructor
  · rw [sub_eq_add_neg,← neg_div,← hFlat _ hPUpper (-u/2)]
    exact mul_le_mul_of_nonneg_left hLower (by positivity)
  · rw [← hFlat _ hPLower (u/2)]
    exact mul_le_mul_of_nonneg_left hUpper (by positivity)

end NHBandPoisson
