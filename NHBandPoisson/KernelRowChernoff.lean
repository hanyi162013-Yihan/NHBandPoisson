module

public import NHBandPoisson.KernelAllocationWeight
public import Mathlib.Analysis.Complex.Exponential

/-! Finite exponential-moment bounds for the Appendix D reference rows. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*}

/-- Chernoff's inequality on a finite nonnegative weighted set. No
normalization is needed, so this also applies to truncated Poisson rows. -/
theorem sum_weighted_upperTail_le (T : Finset I) (w X : I → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (s r : ℝ) (hs : 0 ≤ s) :
    (∑ i ∈ T, if r < X i then w i else 0) ≤
      Real.exp (-s*r) * ∑ i ∈ T, w i*Real.exp (s*X i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [show Real.exp (-s*r)*(w i*Real.exp (s*X i)) = w i*Real.exp (s*(X i-r)) by
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring]
  by_cases h : r<X i
  · rw [ite_eq_left h]
    exact le_mul_of_one_le_right (hw i hi) (Real.one_le_exp (mul_nonneg hs (sub_nonneg.mpr h.le)))
  · rw [ite_eq_right h]
    exact mul_nonneg (hw i hi) (Real.exp_pos _).le

/-- The corresponding two-sided Chernoff bound using both exponential
moments. -/
theorem sum_weighted_absTail_le (T : Finset I) (w X : I → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (s r v : ℝ) (hs : 0 ≤ s)
    (hp : ∑ i ∈ T, w i*Real.exp (s*X i) ≤ Real.exp v)
    (hn : ∑ i ∈ T, w i*Real.exp (s*(-X i)) ≤ Real.exp v) :
    (∑ i ∈ T, if r < |X i| then w i else 0) ≤ 2 * Real.exp (v-s*r) := by
  have hPoint (i : I) (hi : i∈T) : (if r < |X i| then w i else 0) ≤
      (if r<X i then w i else 0) + (if r< -X i then w i else 0) := by
    have hzero (x : ℝ) : 0 ≤ if r<x then w i else 0 := by split <;> simp [hw i hi]
    by_cases h : 0 ≤ X i
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (hzero (-X i))
    · rw [abs_of_neg (lt_of_not_ge h)]
      exact le_add_of_nonneg_left (hzero (X i))
  calc
    _ ≤ ∑ i ∈ T, ((if r<X i then w i else 0)+(if r< -X i then w i else 0)) := Finset.sum_le_sum hPoint
    _ ≤ Real.exp (-s*r)*(∑ i ∈ T, w i*Real.exp (s*X i)) +
        Real.exp (-s*r)*(∑ i ∈ T, w i*Real.exp (s*(-X i))) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_weighted_upperTail_le T w X hw s r hs)
        (sum_weighted_upperTail_le T w (fun i ↦ -X i) hw s r hs)
    _ ≤ Real.exp (-s*r)*Real.exp v + Real.exp (-s*r)*Real.exp v := by
      exact add_le_add (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
    _ = _ := by rw [← Real.exp_add,show -s*r+v=v-s*r by ring]; ring

theorem truncatedPoisson_centered_expMoment_le (N : ℕ) (t s : ℝ) (ht : 0 ≤ t) :
    (∑ l ∈ Finset.range N, kernelPoissonWeight t l * Real.exp (s*((l : ℝ)-t))) ≤
      Real.exp (t*(Real.exp s-1-s)) := by
  have h (l : ℕ) : kernelPoissonWeight t l * Real.exp (s*((l : ℝ)-t)) =
      Real.exp (-t-s*t) * ((t*Real.exp s)^l/(l.factorial : ℝ)) := by
    unfold kernelPoissonWeight
    rw [mul_sub,Real.exp_sub,mul_comm s (l : ℝ),Real.exp_nat_mul,mul_pow,
      Real.exp_sub]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  calc
    _ ≤ Real.exp (-t-s*t)*Real.exp (t*Real.exp s) :=
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg ht (Real.exp_pos _).le) N)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem truncatedPoisson_centered_expMoment_quadratic (N : ℕ) (t s A : ℝ) (ht : 0 ≤ t)
    (htA : t ≤ A) (hs : |s| ≤ 1) :
    (∑ l ∈ Finset.range N, kernelPoissonWeight t l * Real.exp (s*((l : ℝ)-t))) ≤
      Real.exp (A*s^2) := by
  refine (truncatedPoisson_centered_expMoment_le N t s ht).trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hs)) ht).trans
    (mul_le_mul_of_nonneg_right htA (sq_nonneg s))

theorem truncatedPoisson_scaled_absTail_le (W N : ℕ) (q ε : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 2) :
    (∑ l ∈ Finset.range N, if (W : ℝ)*ε < |(l : ℝ)-(W : ℝ)*q| then kernelPoissonWeight ((W : ℝ)*q) l else 0) ≤
      2 * Real.exp (-(W : ℝ)*ε^2/4) := by
  let t := (W : ℝ)*q
  let s := ε/2
  have ht : 0 ≤ t := by unfold t; positivity
  have htW : t ≤ (W : ℝ) := by
    simpa [t] using mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg W : 0 ≤ (W : ℝ))
  have hs : 0 ≤ s := by unfold s; positivity
  have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs]; unfold s; linarith
  have hs2 : |-s| ≤ 1 := by simpa using hs1
  have hw (l : ℕ) (_ : l ∈ Finset.range N) : 0 ≤ kernelPoissonWeight t l := by
    unfold kernelPoissonWeight
    positivity
  have hp := truncatedPoisson_centered_expMoment_quadratic N t s W ht htW hs1
  have hn := truncatedPoisson_centered_expMoment_quadratic N t (-s) W ht htW hs2
  simp only [neg_sq,neg_mul] at hn
  have hbound := sum_weighted_absTail_le (Finset.range N) (kernelPoissonWeight t)
    (fun l : ℕ ↦ (l : ℝ)-t) hw s (W*ε) (W*s^2) hs hp (by simpa only [mul_neg] using hn)
  have hexp : (W : ℝ)*s^2-s*(W*ε) = -(W : ℝ)*ε^2/4 := by unfold s; ring
  rw [hexp] at hbound
  exact hbound

end NHBandPoisson
