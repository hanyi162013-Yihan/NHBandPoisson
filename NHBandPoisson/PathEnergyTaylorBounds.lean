module

public import NHBandPoisson.PathPotential
public import Mathlib.Analysis.Complex.Exponential

/-! Uniform elementary Taylor bounds for the interior path energy. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem abs_exp_sub_quadratic_le_cubic (x : ℝ) (hx : |x|≤1) :
    |Real.exp x-1-x-x^2/2| ≤ |x|^3 := by
  have h := Real.exp_bound (n := 3) hx (by norm_num)
  calc
    _ = |Real.exp x - ∑ m ∈ Finset.range 3, x^m/(m.factorial : ℝ)| := by
      congr 1
      norm_num [Finset.sum_range_succ]
      ring
    _ ≤ |x|^3 * ((4 : ℝ)/(6*3)) := by simpa [Nat.factorial] using h
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)

/-- The rational coefficient multiplying the directional exponential
increment, expressed using the perturbation of the neighborhood sum. -/
noncomputable def pathDirectionalKernel (q w : ℝ) : ℝ := (3+w-3*q)/(3+w)^2

noncomputable def pathDirectionalKernelConstant (q : ℝ) : ℝ := (1-q)/3

noncomputable def pathDirectionalKernelLinear (q : ℝ) : ℝ := (2*q-1)/9

theorem pathDirectionalKernel_remainder (q w : ℝ) (hw : 3+w≠0) :
    pathDirectionalKernel q w - pathDirectionalKernelConstant q - pathDirectionalKernelLinear q*w =
      w^2*(-(pathDirectionalKernelConstant q+6*pathDirectionalKernelLinear q)-pathDirectionalKernelLinear q*w)/(3+w)^2 := by
  unfold pathDirectionalKernel pathDirectionalKernelConstant pathDirectionalKernelLinear
  field_simp [hw]
  ring

theorem pathDirectionalKernel_coeff_bounds (q : ℝ) (hq : 0 ≤ q) (hq' : q≤1) :
    |pathDirectionalKernelConstant q|≤1 ∧ |pathDirectionalKernelLinear q|≤1 := by
  unfold pathDirectionalKernelConstant pathDirectionalKernelLinear
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem pathDirectionalKernel_remainder_le (q w : ℝ) (hq : 0 ≤ q) (hq' : q≤1)
    (hw : |w|≤2) (hD : 1 ≤ 3+w) :
    |pathDirectionalKernel q w - pathDirectionalKernelConstant q - pathDirectionalKernelLinear q*w| ≤ 9*w^2 := by
  let c := pathDirectionalKernelConstant q
  let d := pathDirectionalKernelLinear q
  have hcd := pathDirectionalKernel_coeff_bounds q hq hq'
  have hD0 : 0 < 3+w := by linarith
  have hD1 : 1 ≤ (3+w)^2 := one_le_pow₀ hD
  rw [pathDirectionalKernel_remainder q w hD0.ne',abs_div,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg (3+w))]
  have h1 : |-(c+6*d)-d*w| ≤ 9 := by
    calc
      _ = |-(c+6*d) + -(d*w)| := by ring_nf
      _ ≤ |-(c+6*d)|+|-(d*w)| := abs_add_le ..
      _ = |c+6*d| + |d| * |w| := by rw [abs_neg,abs_neg,abs_mul]
      _ ≤ |c|+|6*d|+|d| * |w| := add_le_add (abs_add_le ..) le_rfl
      _ = |c|+6*|d|+|d| * |w| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ)≤6)]
      _ ≤ _ := by
        have hp : |d| * |w|≤(1 : ℝ)*2 := mul_le_mul hcd.2 hw (abs_nonneg _) (by norm_num)
        linarith only [hcd.1,hcd.2,hp]
  change |w|^2*|-(c+6*d)-d*w|/(3+w)^2 ≤ _
  calc
    _ ≤ |w|^2*|-(c+6*d)-d*w| := div_le_self (by positivity) hD1
    _ ≤ |w|^2*9 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := by rw [sq_abs,mul_comm]

end NHBandPoisson
