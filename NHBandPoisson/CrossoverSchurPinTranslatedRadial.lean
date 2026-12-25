module

public import NHBandPoisson.CrossoverCanonicalPinGlobalAverage

/-! Radial translations are controlled by their summed Hilbert–Schmidt
size regardless of the unshifted radii. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

open scoped Matrix.Norms.Frobenius in
private theorem pinHS_frob (A : M) : crossoverSchurPinHS A=‖A‖ := by
  rw [crossoverSchurPinHS,ginibreComplexFrobeniusSq,Matrix.frobenius_norm_def,Real.sqrt_eq_rpow,Finset.sum_comm]
  norm_num

open scoped Matrix.Norms.Frobenius in
theorem crossoverSchurPinRadialPolynomial_add_le (A B : M) :
    crossoverSchurPinRadialPolynomial (A+B) ≤ crossoverSchurPinRadialPolynomial A*Real.exp (16*crossoverSchurPinHS B) := by
  let a := crossoverSchurPinHS A
  let b := crossoverSchurPinHS B
  have ha₀ : 0≤a := Real.sqrt_nonneg _
  have hb₀ : 0≤b := Real.sqrt_nonneg _
  have ha : a^2=ginibreComplexFrobeniusSq A := Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)
  have hs : crossoverSchurPinHS (A+B)≤a+b := by
    simp only [a,b,pinHS_frob]
    exact norm_add_le A B
  have he : crossoverSchurPinHS (A+B)^2≤(a+b)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [show crossoverSchurPinHS (A+B)^2=ginibreComplexFrobeniusSq (A+B) from Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)] at he
  have h₁ : a≤2+a^2 := by nlinarith only [sq_nonneg (a-1)]
  have h₂ : (1:ℝ)≤2+a^2 := by nlinarith [sq_nonneg a]
  have hBound : (2+ginibreComplexFrobeniusSq (A+B))/4 ≤ ((2+ginibreComplexFrobeniusSq A)/4)*(1+b)^2 := by
    rw [← ha]
    nlinarith only [he,mul_le_mul_of_nonneg_right h₁ hb₀,mul_le_mul_of_nonneg_right h₂ (sq_nonneg b)]
  have hp := pow_le_pow_left₀ (div_nonneg (by linarith [ginibreComplexFrobeniusSq_nonneg (A+B)]) (by norm_num)) hBound 8
  rw [mul_pow,← pow_mul] at hp
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (crossoverSchurPinRadialPolynomial_nonneg A)
  have hh := pow_le_pow_left₀ (by positivity : 0≤1+b) (by simpa only [add_comm] using Real.add_one_le_exp b) 16
  rw [← Real.exp_nat_mul] at hh
  exact hh

theorem prod_crossoverSchurPinRadialPolynomial_add_le {J : Type*} [Fintype J] (R S : J → M) {B : ℝ}
    (hS : (∑ i, crossoverSchurPinHS (S i))≤B) :
    (∏ i, crossoverSchurPinRadialPolynomial (R i+S i)) ≤ (∏ i, crossoverSchurPinRadialPolynomial (R i))*Real.exp (16*B) := by
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ ↦ crossoverSchurPinRadialPolynomial_nonneg (R i+S i))
    (fun i _ ↦ crossoverSchurPinRadialPolynomial_add_le (R i) (S i))
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Finset.prod_nonneg (fun i _ ↦ crossoverSchurPinRadialPolynomial_nonneg _)))

end NHBandPoisson
