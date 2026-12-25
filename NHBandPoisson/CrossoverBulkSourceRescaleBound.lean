module

public import NHBandPoisson.CrossoverBulkOrbitalSourceNormalization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Rescaling the microscopic exponent from the minor width to the
ambient width costs one small scalar times an exponential moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem norm_exp_mul_one_add_sub_exp_le {s : ℝ} (hs : |s|≤1) (z : ℂ) :
    ‖Complex.exp ((1+(s:ℂ))*z)-Complex.exp z‖≤|s| *Real.exp (3*‖z‖) := by
  let y := (s:ℂ)*z
  have hy : ‖y‖=|s| *‖z‖ := by rw [show y=(s:ℂ)*z from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hy' : ‖y‖≤‖z‖ := by rw [hy]; exact mul_le_of_le_one_left (norm_nonneg _) hs
  have hSeries : ‖Complex.exp y-1‖≤‖y‖*Real.exp ‖y‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp y 1
  have hProduct : Complex.exp ((1+(s:ℂ))*z)-Complex.exp z=Complex.exp z*(Complex.exp y-1) := by
    rw [add_mul,one_mul,Complex.exp_add,mul_sub,mul_one]
  rw [hProduct,norm_mul]
  calc
    _ ≤ Real.exp ‖z‖*(‖y‖*Real.exp ‖y‖) :=
      mul_le_mul (Complex.norm_exp_le_exp_norm _) hSeries (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ Real.exp ‖z‖*(|s| *‖z‖*Real.exp ‖z‖) := by
      rw [hy] at hy' ⊢
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy') (by positivity)) (Real.exp_nonneg _)
    _ ≤ Real.exp ‖z‖*(|s| *Real.exp ‖z‖*Real.exp ‖z‖) := by
      have hz : ‖z‖≤Real.exp ‖z‖ := (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (Real.add_one_le_exp _)
      gcongr
    _ = _ := by
      rw [show 3*‖z‖=‖z‖+(‖z‖+‖z‖) by ring,Real.exp_add,Real.exp_add]
      ring

theorem tendsto_integral_bulkSourceRescale_error {S : ℕ→Type*}
    [∀ n, MeasurableSpace (S n)] (μ : ∀ n,Measure (S n))
    {s : ℕ→ℝ} (hs : Tendsto s atTop (𝓝 0)) (Z F : ∀ n,S n→ℂ)
    {C : ℝ}
    (hMoment : ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (3*‖Z n x‖)*‖F n x‖) (μ n) ∧
        (∫ x,Real.exp (3*‖Z n x‖)*‖F n x‖ ∂μ n)≤C) :
    Tendsto (fun n ↦ ∫ x,(Complex.exp ((1+(s n:ℂ))*Z n x)-Complex.exp (Z n x))*F n x
      ∂μ n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n ↦ |s n| * C) atTop (𝓝 0) from by
    simpa using hs.abs.mul_const C)
  have hs₀ : Tendsto (fun n ↦ |s n|) atTop (𝓝 0) := by simpa using hs.abs
  filter_upwards [hMoment,hs₀.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn hn'
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x,|s n| *(Real.exp (3*‖Z n x‖)*‖F n x‖) ∂μ n := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (hn.1.const_mul _) (.of_forall ?_)
      intro x
      change ‖(Complex.exp ((1+(s n:ℂ))*Z n x)-Complex.exp (Z n x))*F n x‖≤
        |s n| * (Real.exp (3*‖Z n x‖)*‖F n x‖)
      rw [norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_exp_mul_one_add_sub_exp_le hn' _) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hn.2 (abs_nonneg _)

end NHBandPoisson
