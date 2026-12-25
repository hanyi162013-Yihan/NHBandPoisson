module

public import NHBandPoisson.CrossoverCenterNormalizationBalance
public import NHBandPoisson.CrossoverCenterWishartMomentLimit
public import NHBandPoisson.CrossoverPathFunctional

/-! The deterministic Gaussian and radial normalizations yield the
claimed scalar prefactor after the two pressures and edge exponent. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem crossoverCenterPrefactor_eq_pressure_and_edge (k : ℕ) (τ c : ℝ) :
    let d := (k+1:ℝ)
    let T := crossoverBrownianTime τ
    let P := Real.exp (τ*crossoverPositivePressure k 0) *
      (Real.exp (-τ*d^3/2)*Real.exp (τ*((-14*d^3+7*d)/48+d^3/2)))
    crossoverCompactPrefactor (k+1) τ c =
      ((c*(2*Real.pi*T)^(d^2/2)*P:ℝ):ℂ)*ginibreUnitarySpectralHeat (k+1) T 1 := by
  intro d T P
  have h : P=Real.exp (-τ*d*(d^2-1)/16) := by
    simpa only [P,d,Nat.cast_add,Nat.cast_one] using crossoverCenterPositiveCompactPressure_product k τ
  rw [h]
  unfold crossoverCompactPrefactor
  simp only [T,d,Nat.cast_add,Nat.cast_one]

set_option maxHeartbeats 7000000 in
theorem tendsto_crossoverCenterPrefactor_with_radial_normalizations
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) (c : ℝ) :
    let N n := W n*(l n+1)
    let d := (k+1:ℝ)
    let T := crossoverBrownianTime τ
    let P := Real.exp (τ*crossoverPositivePressure k 0) *
      (Real.exp (-τ*d^3/2)*Real.exp (τ*((-14*d^3+7*d)/48+d^3/2)))
    let h := ((c*(2*Real.pi*T)^(d^2/2)*P:ℝ):ℂ)*ginibreUnitarySpectralHeat (k+1) T 1
    Tendsto (fun n ↦
      (((ginibreDenseMoment ((W n-(k+1))*(l n+1)) (k+1) (N n)/
        ginibreDenseMoment (N n-(k+1)) (k+1) (N n))*
        (((W n-(k+1):ℕ):ℝ)/(W n:ℝ))^(d^2*(l n:ℝ)/2)*
        crossoverCenterWishartMomentPolynomial (k+1) (k+1) (W n:ℝ)⁻¹^(l n+1):ℝ):ℂ)*h)
      atTop (𝓝 (crossoverCompactPrefactor (k+1) τ c)) := by
  intro N d T P h
  have h₁ := tendsto_crossoverCenterGaussianMomentRatio_mul_widthNormalizer (k+1) l W hl hW hWidth hRatio
  have h₂ := tendsto_crossoverCenterWishartMomentPolynomial_pow (k+1) (k+1)
    (fun n ↦ (W n:ℝ)) (fun n ↦ l n+1) hWidth (by simpa only [Nat.cast_add,Nat.cast_one] using hRatio)
  simp only [crossoverCenterWishartMomentDerivative_rank,mul_zero,Real.exp_zero] at h₂
  have h₃ := h₁.mul h₂
  rw [one_mul] at h₃
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp h₃).mul_const h
  rw [Complex.ofReal_one,one_mul] at hc
  have hh : h=crossoverCompactPrefactor (k+1) τ c := (crossoverCenterPrefactor_eq_pressure_and_edge k τ c).symm
  simpa only [hh,d,Nat.cast_add,Nat.cast_one,Function.comp_apply] using hc

end NHBandPoisson
