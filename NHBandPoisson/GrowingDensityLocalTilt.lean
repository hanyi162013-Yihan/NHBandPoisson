module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import NHBandPoisson.Energy

/-! The two incident log increments give the linear and quadratic
coefficients of the pin tilt in the v64 disk expansion. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def growingDensityLocalTilt (q a b s : ℝ) : ℝ :=
  3*q/(1+Real.exp (-a*s)+Real.exp (b*s))

theorem growingDensityLocalTilt_eq_neighborhoodRatio (q a b s : ℝ) :
    growingDensityLocalTilt q a b s=3*q/neighborhoodRatio (a*s) (b*s) := by
  simp only [growingDensityLocalTilt,neighborhoodRatio,neg_mul]

@[simp]
theorem growingDensityLocalTilt_zero (q a b : ℝ) : growingDensityLocalTilt q a b 0=q := by
  simp [growingDensityLocalTilt]
  ring

theorem hasDerivAt_growingDensityLocalTilt_flat (q a b : ℝ) :
    HasDerivAt (growingDensityLocalTilt q a b) (q*(a-b)/3) 0 := by
  let D (s : ℝ) := 1+Real.exp (-a*s)+Real.exp (b*s)
  have hD : HasDerivAt D (-a+b) 0 := by
    have hA := (Real.hasDerivAt_exp ((-a)*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (-a))
    have hB := (Real.hasDerivAt_exp (b*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul b)
    simpa [D,Function.comp_def] using (hA.const_add 1).fun_add hB
  have hPos : D 0≠0 := by unfold D; positivity
  change HasDerivAt (fun s ↦ 3*q/D s) _ 0
  convert (hasDerivAt_const (0:ℝ) (3*q)).fun_div hD hPos using 1
  unfold D
  simp
  ring

theorem hasDerivAt_deriv_growingDensityLocalTilt_flat (q a b : ℝ) :
    HasDerivAt (deriv (growingDensityLocalTilt q a b)) (-(q/9)*(a^2+4*a*b+b^2)) 0 := by
  let D (s : ℝ) := 1+Real.exp (-a*s)+Real.exp (b*s)
  let E (s : ℝ) := (-a)*Real.exp (-a*s)+b*Real.exp (b*s)
  have hD (s : ℝ) : HasDerivAt D (E s) s := by
    have hA := (Real.hasDerivAt_exp ((-a)*s)).comp s ((hasDerivAt_id s).const_mul (-a))
    have hB := (Real.hasDerivAt_exp (b*s)).comp s ((hasDerivAt_id s).const_mul b)
    convert (hA.const_add 1).fun_add hB using 1
    · rfl
    · simp [E,mul_comm]
  have hD₀ (s : ℝ) : D s≠0 := by unfold D; positivity
  have hRead : deriv (growingDensityLocalTilt q a b)=(fun s ↦ (-3*q)*E s/(D s)^2) := by
    funext s
    have h := ((hasDerivAt_const s (3*q)).fun_div (hD s) (hD₀ s)).deriv
    change deriv (growingDensityLocalTilt q a b) s=_ at h
    rw [h]
    ring
  have hE : HasDerivAt E (a^2+b^2) 0 := by
    have hA := (Real.hasDerivAt_exp ((-a)*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (-a))
    have hB := (Real.hasDerivAt_exp (b*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul b)
    convert (hA.const_mul (-a)).fun_add (hB.const_mul b) using 1
    · rfl
    · simp
      ring
  rw [hRead]
  have hSq : (D 0)^2≠0 := pow_ne_zero _ (hD₀ 0)
  convert (hE.const_mul (-3*q)).fun_div ((hD 0).fun_pow 2) hSq using 1
  unfold D E
  simp
  ring

end NHBandPoisson
