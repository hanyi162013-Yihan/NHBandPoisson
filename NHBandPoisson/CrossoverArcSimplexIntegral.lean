module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The normalized simplex integral in the short-arc coefficient
reduces to an elementary factorial expression. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem integral_crossoverArc_beta_powers (m n : ℕ) :
    (∫ t in (0:ℝ)..1,t^m*(1-t)^n)=
      (m.factorial:ℝ)*(n.factorial:ℝ)/((m+n+1).factorial:ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = Complex.betaIntegral ((m:ℂ)+1) ((n:ℂ)+1) := by
      rw [← intervalIntegral.integral_ofReal]
      unfold Complex.betaIntegral
      simp only [add_sub_cancel_right,Complex.cpow_natCast,Complex.ofReal_mul,
        Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]
    _ = _ := by
      have hm : 0<((m:ℂ)+1).re := by simp; positivity
      have hn : 0<((n:ℂ)+1).re := by simp; positivity
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hm hn,
        Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial]
      rw [show (m:ℂ)+1+((n:ℂ)+1)=((m+n+1:ℕ):ℂ)+1 by push_cast; ring,
        Complex.Gamma_nat_eq_factorial]

theorem integral_crossoverArc_beta_powers_scaled (m n : ℕ) (d : ℝ) :
    (∫ t in (0:ℝ)..d,t^m*(d-t)^n)=
      d^(m+n+1)*((m.factorial:ℝ)*(n.factorial:ℝ)/((m+n+1).factorial:ℝ)) := by
  have hFactor (t : ℝ) : (d*t)^m*(d-d*t)^n=d^(m+n)*(t^m*(1-t)^n) := by
    rw [show d-d*t=d*(1-t) by ring,mul_pow,mul_pow,pow_add]
    ring
  calc
    _ = d*(∫ t in (0:ℝ)..1,(d*t)^m*(d-d*t)^n) := by
      symm
      simpa only [smul_eq_mul,mul_zero,mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (f:=fun t : ℝ ↦ t^m*(d-t)^n)
          (a:=0) (b:=1) d)
    _ = _ := by
      simp_rw [hFactor,intervalIntegral.integral_const_mul]
      rw [integral_crossoverArc_beta_powers,pow_succ]
      ring

theorem integral_crossoverArc_simplex_weight (m : ℕ) (d : ℝ) :
    (∫ a in (0:ℝ)..d, a^m*(∫ b in (0:ℝ)..(d-a), b^m*(d-a-b)))/
      (m.factorial:ℝ)^2 = d^(2*m+3)/((2*m+3).factorial:ℝ) := by
  have hInner (a : ℝ) : (∫ b in (0:ℝ)..(d-a), b^m*(d-a-b))=
      (m.factorial:ℝ)/((m+2).factorial:ℝ)*(d-a)^(m+2) := by
    simpa only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one,mul_comm] using
      integral_crossoverArc_beta_powers_scaled m 1 (d-a)
  simp_rw [hInner]
  have hFactor (a : ℝ) : a^m*((m.factorial:ℝ)/((m+2).factorial:ℝ)*(d-a)^(m+2))=
      (m.factorial:ℝ)/((m+2).factorial:ℝ)*(a^m*(d-a)^(m+2)) := by ring
  simp_rw [hFactor,intervalIntegral.integral_const_mul]
  rw [integral_crossoverArc_beta_powers_scaled,show m+(m+2)+1=2*m+3 by omega]
  have h₀ : (m.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₁ : ((m+2).factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : ((2*m+3).factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h₀,h₁,h₂]

end NHBandPoisson
