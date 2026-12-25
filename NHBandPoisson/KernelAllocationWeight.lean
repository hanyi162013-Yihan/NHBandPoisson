module

public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-! The endpoint factorials and the reference weights in Appendix D. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- Forced-label count followed by a bijection of the remaining labels. -/
theorem choose_mul_remaining_factorial (m l : ℕ) (hl : l ≤ m) :
    (m.choose l : ℝ) * ((m-l).factorial : ℝ) = (m.factorial : ℝ) / (l.factorial : ℝ) := by
  apply (eq_div_iff (by positivity : (l.factorial : ℝ) ≠ 0)).mpr
  calc
    (m.choose l : ℝ) * ((m-l).factorial : ℝ) * (l.factorial : ℝ) =
        (m.choose l : ℝ) * (l.factorial : ℝ) * ((m-l).factorial : ℝ) := by ring
    _ = m.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl

/-- Omitting one specified transverse row reduces the forced-label count by
the fraction of labels that remain free. -/
theorem choose_omitted_mul_remaining_factorial (m l : ℕ) (hm : 0 < m) (hl : l ≤ m) :
    ((m-1).choose l : ℝ) * ((m-l).factorial : ℝ) =
      ((m.factorial : ℝ) / (l.factorial : ℝ)) * (((m-l : ℕ) : ℝ) / (m : ℝ)) := by
  rcases lt_or_eq_of_le hl with hlt | rfl
  · have hle : l ≤ m-1 := by omega
    have hd : m-l = (m-1-l)+1 := by omega
    have hs : (m-1)+1 = m := by omega
    have hf : m.factorial = m * (m-1).factorial := by
      conv_lhs => rw [← hs]
      rw [Nat.factorial_succ, hs]
    calc
      ((m-1).choose l : ℝ) * ((m-l).factorial : ℝ) =
          ((m-l : ℕ) : ℝ) * (((m-1).choose l : ℝ) * ((m-1-l).factorial : ℝ)) := by
        have hF : (m-l).factorial = (m-l) * (m-1-l).factorial := by
          conv_lhs => rw [hd]
          rw [Nat.factorial_succ, ← hd]
        rw [hF, Nat.cast_mul]
        ring
      _ = _ := by
        rw [choose_mul_remaining_factorial (m-1) l hle, hf, Nat.cast_mul]
        field_simp
  · have hlt : l-1 < l := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Poisson probability in the rowwise reference draw. -/
noncomputable def kernelPoissonWeight (t : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-t) * t ^ l / (l.factorial : ℝ)

/-- Uniform three-cell multinomial probability with the given cell counts. -/
noncomputable def kernelMultinomialWeight (a : ℕ) (B : Fin 3 → ℕ) : ℝ :=
  (1 / 3 : ℝ) ^ a * ((a.factorial : ℝ) / ∏ j, (B j).factorial)

/-- The real-valued factorial formula agrees with the multinomial
coefficient for counts summing to the indicated total. -/
theorem kernelMultinomialWeight_eq (a : ℕ) (B : Fin 3 → ℕ) (hB : ∑ j, B j = a) :
    kernelMultinomialWeight a B = (1 / 3 : ℝ) ^ a * (Nat.multinomial Finset.univ B : ℝ) := by
  unfold kernelMultinomialWeight
  congr 1
  apply (div_eq_iff ?_).mpr
  · have hN := Nat.multinomial_spec Finset.univ B
    rw [hB] at hN
    exact_mod_cast hN.symm.trans (mul_comm _ _)
  · rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ by positivity)

/-- The mass-independent conversion from the factorial weight to the
Poisson–multinomial reference weight for one table row. -/
theorem kernelAllocationWeight_eq_reference (t : ℝ) (l a : ℕ) (B : Fin 3 → ℕ) :
    ((3*t)^l / (l.factorial : ℝ)) * ((a.factorial : ℝ) / ∏ j, (B j).factorial) =
      (Real.exp t * (3 : ℝ)^(l+a)) * (kernelPoissonWeight t l * kernelMultinomialWeight a B) := by
  unfold kernelPoissonWeight kernelMultinomialWeight
  rw [Real.exp_neg, mul_pow, pow_add, div_pow, one_pow]
  have hE := Real.exp_ne_zero t
  have hp : (3 : ℝ)^a ≠ 0 := by positivity
  have hl : (l.factorial : ℝ) ≠ 0 := by positivity
  have hB : (∏ j, ((B j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  field_simp [hE, hp, hl, hB]

/-- Removing one marked column from the count in a nonempty allocation cell. -/
theorem one_div_omitted_factorial (b : ℕ) (hb : 0 < b) :
    ((b-1).factorial : ℝ)⁻¹ = (b : ℝ) / (b.factorial : ℝ) := by
  have hs : b-1+1 = b := by omega
  have hf : b.factorial = b * (b-1).factorial := by
    conv_lhs => rw [← hs]
    rw [Nat.factorial_succ, hs]
  rw [hf, Nat.cast_mul]
  field_simp

end NHBandPoisson
