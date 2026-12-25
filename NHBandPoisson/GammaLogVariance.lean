module

public import NHBandPoisson.GammaTiltedLogMoments

/-! The second logarithmic moment of a natural-shape gamma law
is determined by the corresponding second harmonic sum. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

def harmonicSecond (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (((j + 1 : ℕ) : ℝ)⁻¹) ^ 2

theorem harmonicSecond_succ (n : ℕ) :
    harmonicSecond (n + 1) = harmonicSecond n + (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 :=
  Finset.sum_range_succ _ n

theorem integral_unitExp_pow_mul_log_sq (n : ℕ) :
    (∫ x : ℝ, x ^ n * Real.log x ^ 2 ∂expMeasure 1) =
      (n.factorial : ℝ) * (((harmonic n : ℝ) - Real.eulerMascheroniConstant) ^ 2 +
        (Real.pi ^ 2 / 6 - harmonicSecond n)) := by
  induction n with
  | zero =>
    simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, harmonic_zero, Rat.cast_zero, zero_sub,
      neg_sq, harmonicSecond, Finset.range_zero, Finset.sum_empty, sub_zero, add_comm] using
      integral_unitExp_log_sq
  | succ n ih =>
    rw [integral_unitExp_pow_mul_log_sq_succ, ih, integral_unitExp_pow_mul_log, harmonicSecond_succ,
      harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.factorial_succ, Nat.cast_mul]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
    ring

theorem integral_gammaNatShape_pow_mul_log_sq (n k : ℕ) :
    (∫ x : ℝ, x ^ k * Real.log x ^ 2 ∂gammaMeasure (n + 1) 1) =
      ((n + k).factorial : ℝ) / (n.factorial : ℝ) *
        (((harmonic (n + k) : ℝ) - Real.eulerMascheroniConstant) ^ 2 +
          (Real.pi ^ 2 / 6 - harmonicSecond (n + k))) := by
  rw [integral_gammaNatShape_eq_unitExp]
  simp_rw [← mul_assoc, ← pow_add, integral_unitExp_pow_mul_log_sq]
  ring

theorem memLp_gammaNatShape_log_two (n : ℕ) : MemLp Real.log 2 (gammaMeasure (n + 1) 1) :=
  (memLp_two_iff_integrable_sq Real.measurable_log.aestronglyMeasurable).mpr
    (by simpa only [pow_zero, one_mul] using integrable_gammaNatShape_pow_mul_log_sq n 0)

theorem variance_gammaNatShape_log (n : ℕ) :
    variance Real.log (gammaMeasure (n + 1) 1) = Real.pi ^ 2 / 6 - harmonicSecond n := by
  letI : IsProbabilityMeasure (gammaMeasure (n + 1) 1) := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hF : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hMean : (∫ x, Real.log x ∂gammaMeasure (n + 1) 1) =
      (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
    simpa only [pow_zero, one_mul, add_zero, div_self hF] using integral_gammaNatShape_pow_mul_log n 0
  have hSq : (∫ x, Real.log x ^ 2 ∂gammaMeasure (n + 1) 1) =
      ((harmonic n : ℝ) - Real.eulerMascheroniConstant) ^ 2 +
        (Real.pi ^ 2 / 6 - harmonicSecond n) := by
    simpa only [pow_zero, one_mul, add_zero, div_self hF] using integral_gammaNatShape_pow_mul_log_sq n 0
  rw [variance_eq_sub (memLp_gammaNatShape_log_two n)]
  change (∫ x, Real.log x ^ 2 ∂gammaMeasure (n + 1) 1) -
    (∫ x, Real.log x ∂gammaMeasure (n + 1) 1) ^ 2 = _
  rw [hMean, hSq]
  ring

theorem integral_gammaNatShape_pow_mul_centeredLog (n k : ℕ) (c : ℝ) :
    (∫ x : ℝ, x ^ k * (Real.log x - c) ∂gammaMeasure (n + 1) 1) =
      ((n + k).factorial : ℝ) / (n.factorial : ℝ) *
        ((harmonic (n + k) : ℝ) - Real.eulerMascheroniConstant - c) := by
  simp_rw [mul_sub]
  rw [integral_sub (integrable_gammaNatShape_pow_mul_log n k) ((integrable_gammaNatShape_pow n k).mul_const c),
    integral_mul_const, integral_gammaNatShape_pow_mul_log, integral_gammaNatShape_pow]
  ring

theorem integrable_gammaNatShape_pow_mul_centeredLog (n k : ℕ) (c : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ k * (Real.log x - c)) (gammaMeasure (n + 1) 1) := by
  simp_rw [mul_sub]
  exact (integrable_gammaNatShape_pow_mul_log n k).sub ((integrable_gammaNatShape_pow n k).mul_const c)

theorem integral_gammaNatShape_pow_mul_centeredLog_sq (n k : ℕ) (c : ℝ) :
    (∫ x : ℝ, x ^ k * (Real.log x - c) ^ 2 ∂gammaMeasure (n + 1) 1) =
      ((n + k).factorial : ℝ) / (n.factorial : ℝ) *
        (((harmonic (n + k) : ℝ) - Real.eulerMascheroniConstant - c) ^ 2 +
          (Real.pi ^ 2 / 6 - harmonicSecond (n + k))) := by
  have h (x : ℝ) : x ^ k * (Real.log x - c) ^ 2 =
      (x ^ k * Real.log x ^ 2 - (2 * c) * (x ^ k * Real.log x)) + c ^ 2 * x ^ k := by ring
  simp_rw [h]
  have h₂ := integrable_gammaNatShape_pow_mul_log_sq n k
  have h₁ := (integrable_gammaNatShape_pow_mul_log n k).const_mul (2 * c)
  have h₀ := (integrable_gammaNatShape_pow n k).const_mul (c ^ 2)
  have hAdd := integral_add (h₂.sub h₁) h₀
  simp only [Pi.sub_apply] at hAdd
  rw [hAdd, integral_sub h₂ h₁, integral_const_mul, integral_const_mul,
    integral_gammaNatShape_pow_mul_log_sq, integral_gammaNatShape_pow_mul_log, integral_gammaNatShape_pow]
  ring

theorem integrable_gammaNatShape_pow_mul_centeredLog_sq (n k : ℕ) (c : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ k * (Real.log x - c) ^ 2) (gammaMeasure (n + 1) 1) := by
  have h (x : ℝ) : x ^ k * (Real.log x - c) ^ 2 =
      (x ^ k * Real.log x ^ 2 - (2 * c) * (x ^ k * Real.log x)) + c ^ 2 * x ^ k := by ring
  simp_rw [h]
  exact ((integrable_gammaNatShape_pow_mul_log_sq n k).sub
    ((integrable_gammaNatShape_pow_mul_log n k).const_mul (2 * c))).add
      ((integrable_gammaNatShape_pow n k).const_mul (c ^ 2))

end NHBandPoisson
