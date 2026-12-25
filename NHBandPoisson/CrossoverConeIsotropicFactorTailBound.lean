module

public import NHBandPoisson.CrossoverConeIsotropicEulerGramLinearization

/-! On the Gaussian tails the isotropic Cholesky factor's squared norm
is controlled by the explicit Gram trace. -/

public noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

theorem frobenius_norm_sq_eq_crossoverConeGramReadout_trace_re {k : ℕ} (A : M[k]) :
    ‖A‖^2 = (crossoverConeGramReadout A).trace.re := by
  change crossoverConeMatrixFrobeniusNormSq A = (A*Aᴴ).trace.re
  rw [crossoverConeMatrixFrobeniusNormSq_eq_sum,← ginibreHilbertSchmidtSq_eq_sum]
  unfold ginibreHilbertSchmidtSq
  rw [Matrix.trace_mul_comm]

set_option maxHeartbeats 1600000 in
theorem frobenius_norm_sub_one_sq_crossoverConeIsotropicEulerFactorReadout_le (k : ℕ)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ 1) (u : E[k+1]) :
    ‖crossoverConeIsotropicEulerFactorReadout k ht u-1‖^2 ≤
      (6*‖(1:M[k+1])‖^2+(((k+1:ℕ):ℝ)^2)/2) + t*‖u‖^2 := by
  let n : ℝ := ((k+1:ℕ):ℝ)
  let A := crossoverConeIsotropicEulerFactorReadout k ht u
  let H := crossoverConeEulerHermitianReadout k u
  let Z := (1:M[k+1]) + ((Real.sqrt t/2:ℝ):ℂ) • H
  have hG : crossoverConeGramReadout A = Z*Zᴴ+((n*t/4:ℝ):ℂ) • (1:M[k+1]) :=
    crossoverConeIsotropicEulerFactorReadout_gram k ht u
  have hE : ‖A‖^2 = ‖Z‖^2 + n^2*t/4 := by
    rw [frobenius_norm_sq_eq_crossoverConeGramReadout_trace_re,hG,Matrix.trace_add,Complex.add_re]
    rw [← show ‖Z‖^2 = (Z*Zᴴ).trace.re from frobenius_norm_sq_eq_crossoverConeGramReadout_trace_re Z]
    simp only [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re]
    unfold n
    ring
  have hZ : ‖Z‖ ≤ ‖(1:M[k+1])‖+(Real.sqrt t/2)*‖u‖ := by
    unfold Z
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      show ‖H‖ = ‖u‖ from frobenius_norm_crossoverConeEulerHermitianReadout k u]
  have hZA : ‖Z‖^2 ≤ 2*‖(1:M[k+1])‖^2+t*‖u‖^2/2 := by
    have hYSq : ((Real.sqrt t/2)*‖u‖)^2 = t*‖u‖^2/4 := by
      rw [mul_pow,div_pow,Real.sq_sqrt ht.le]
      ring
    calc
      _ ≤ (‖(1:M[k+1])‖+(Real.sqrt t/2)*‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hZ 2
      _ ≤ 2*‖(1:M[k+1])‖^2+2*((Real.sqrt t/2)*‖u‖)^2 := by
        nlinarith only [sq_nonneg (‖(1:M[k+1])‖-(Real.sqrt t/2)*‖u‖)]
      _ = _ := by rw [hYSq]; ring
  have hD : ‖A-1‖^2 ≤ 2*‖A‖^2+2*‖(1:M[k+1])‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A 1) 2
    nlinarith only [h,sq_nonneg (‖A‖-‖(1:M[k+1])‖)]
  have hn := mul_le_mul_of_nonneg_left hT (sq_nonneg n)
  change ‖A-1‖^2 ≤ (6*‖(1:M[k+1])‖^2+n^2/2)+t*‖u‖^2
  nlinarith only [hE,hZA,hD,hn]

end NHBandPoisson
