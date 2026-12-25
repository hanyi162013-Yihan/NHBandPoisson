module

public import NHBandPoisson.KernelAllocationWeight
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Elementary polynomial prefactors from the checked Stirling sequence. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem factorial_ge_expBase (m : ℕ) :
    ((m : ℝ)/Real.exp 1)^m ≤ (m.factorial : ℝ) := by
  by_cases hm : m=0
  · subst m
    simp
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hπ : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
    have hRad : (1 : ℝ) ≤ 2*Real.pi*m := by
      nlinarith only [hm1,hπ,mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hπ)]
    have hS : 1 ≤ Real.sqrt (2*Real.pi*m) := Real.one_le_sqrt.mpr hRad
    exact (le_mul_of_one_le_left (by positivity) hS).trans (Stirling.le_factorial_stirling m)

theorem factorial_le_expBase (m : ℕ) :
    (m.factorial : ℝ) ≤ Real.exp 1*((m : ℝ)+1)*(((m : ℝ)/Real.exp 1)^m) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    change Stirling.stirlingSeq (m+1) ≤ Stirling.stirlingSeq 1 at h
    rw [Stirling.stirlingSeq_one,Stirling.stirlingSeq] at h
    have h1 := (div_le_iff₀ (by positivity :
      0 < Real.sqrt (2*((m+1 : ℕ) : ℝ))*(((m+1 : ℕ) : ℝ)/Real.exp 1)^(m+1))).mp h
    let x : ℝ := ((m+1 : ℕ) : ℝ)
    let p := (x/Real.exp 1)^(m+1)
    have hEq : Real.exp 1/Real.sqrt 2*(Real.sqrt (2*x)*p) = Real.exp 1*Real.sqrt x*p := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]
    have hsqrt : Real.sqrt x ≤ x+1 := by
      have hx : 0 ≤ x := by unfold x; positivity
      exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [sq_nonneg x,hx]⟩
    change ((m+1).factorial : ℝ) ≤ Real.exp 1*(x+1)*p
    calc
      _ ≤ Real.exp 1/Real.sqrt 2*(Real.sqrt (2*x)*p) := h1
      _ = Real.exp 1*Real.sqrt x*p := hEq
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos _).le) (by unfold p x; positivity)

/-- The Poisson probability at the integer part of its parameter is at
least a fixed constant divided by one plus that integer. -/
theorem kernelPoissonWeight_floor_lower (t : ℝ) (m : ℕ) (hl : (m : ℝ) ≤ t) (hu : t ≤ (m : ℝ)+1) :
    Real.exp (-2)/((m : ℝ)+1) ≤ kernelPoissonWeight t m := by
  let E := Real.exp 1
  let x : ℝ := m
  let A := E*(x+1)*(x/E)^m
  have hx : 0 ≤ x := Nat.cast_nonneg m
  have hp : 0 < x^m := by
    cases m with
    | zero => simp
    | succ m => unfold x; positivity
  have hE : 0 < E := Real.exp_pos _
  have hN : 0 < (m.factorial : ℝ) := by positivity
  have hstep : Real.exp (-t)*x^m/A ≤ kernelPoissonWeight t m := by
    unfold kernelPoissonWeight
    exact div_le_div₀ (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hx.trans hl) _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hl m) (Real.exp_pos _).le) hN (factorial_le_expBase m)
  have hEq : Real.exp (-t)*x^m/A = Real.exp (x-t-1)/(x+1) := by
    unfold A
    have hex : Real.exp x = E^m := by
      unfold x E
      rw [← Real.exp_nat_mul,mul_one]
    have hx1 : x+1 ≠ 0 := by positivity
    rw [div_pow,show (x-t-1) = -t + x - 1 by ring,Real.exp_sub,Real.exp_add,hex]
    field_simp [hE.ne',hp.ne',hx1]
    rfl
  calc
    _ ≤ Real.exp (x-t-1)/(x+1) := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hu])) (by positivity)
    _ = Real.exp (-t)*x^m/A := hEq.symm
    _ ≤ _ := hstep

end NHBandPoisson
