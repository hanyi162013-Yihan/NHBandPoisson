module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The angular integral that counts the first-order change between
two competing nearest points when the center moves along a line. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

private theorem integral_neg_pi_pi_eq_twice_of_even {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) :
    (∫ x in -Real.pi..Real.pi, f x) = 2 * ∫ x in (0 : ℝ)..Real.pi, f x := by
  have hLeft : (∫ x in -Real.pi..(0 : ℝ), f x) = ∫ x in (0 : ℝ)..Real.pi, f x := by
    have h := intervalIntegral.integral_comp_neg f (a := 0) (b := Real.pi)
    simpa only [neg_zero, he] using h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-Real.pi) 0) (hf.intervalIntegrable 0 Real.pi), hLeft]
  ring

theorem integral_cos_sub_cos_positivePart_zero_pi {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    (∫ φ in (0 : ℝ)..Real.pi, max 0 (Real.cos φ - Real.cos θ)) =
      Real.sin θ - θ * Real.cos θ := by
  let f (φ : ℝ) := max 0 (Real.cos φ - Real.cos θ)
  have hf : Continuous f := continuous_const.max (Real.continuous_cos.sub continuous_const)
  have hLeft : (∫ φ in (0 : ℝ)..θ, f φ) =
      ∫ φ in (0 : ℝ)..θ, Real.cos φ - Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [uIcc_of_le hθ.1] at hφ
    exact max_eq_right (sub_nonneg.mpr (Real.antitoneOn_cos
      ⟨hφ.1, hφ.2.trans hθ.2⟩ hθ hφ.2))
  have hRight : (∫ φ in θ..Real.pi, f φ) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [uIcc_of_le hθ.2] at hφ
    exact max_eq_left (sub_nonpos.mpr (Real.antitoneOn_cos hθ
      ⟨hθ.1.trans hφ.1, hφ.2⟩ hφ.1))
  change (∫ φ in (0 : ℝ)..Real.pi, f φ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 θ) (hf.intervalIntegrable θ Real.pi), hLeft, hRight, add_zero]
  have hD (φ : ℝ) : HasDerivAt (fun x ↦ Real.sin x - x * Real.cos θ) (Real.cos φ - Real.cos θ) φ := by
    convert (Real.hasDerivAt_sin φ).sub ((hasDerivAt_id φ).mul_const (Real.cos θ)) using 1 <;>
      first | (funext x; rfl) | simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hD x)
    ((Real.continuous_cos.sub (continuous_const (y := Real.cos θ))).intervalIntegrable 0 θ)
  simpa only [Real.sin_zero, zero_mul, sub_zero] using h

theorem integral_cos_sub_cos_positivePart_neg_pi_pi {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    (∫ φ in -Real.pi..Real.pi, max 0 (Real.cos φ - Real.cos θ)) =
      2 * (Real.sin |θ| - |θ| * Real.cos θ) := by
  have hF : Continuous (fun φ : ℝ ↦ max 0 (Real.cos φ - Real.cos θ)) :=
    continuous_const.max (Real.continuous_cos.sub continuous_const)
  rw [integral_neg_pi_pi_eq_twice_of_even hF (fun x ↦ by simp)]
  have hAbs : |θ| ∈ Icc (0 : ℝ) Real.pi := ⟨abs_nonneg θ, abs_le.mpr hθ⟩
  have h := integral_cos_sub_cos_positivePart_zero_pi hAbs
  simpa only [Real.cos_abs] using congrArg (fun t : ℝ ↦ 2*t) h

theorem integral_integral_cos_sub_cos_positivePart :
    (∫ θ in -Real.pi..Real.pi, ∫ φ in -Real.pi..Real.pi, max 0 (Real.cos φ - Real.cos θ)) = 16 := by
  let f (θ : ℝ) := Real.sin |θ| - |θ| * Real.cos θ
  have hf : Continuous f :=
    (Real.continuous_sin.comp continuous_abs).sub (continuous_abs.mul Real.continuous_cos)
  have he (θ : ℝ) : (2*f (-θ)) = 2*f θ := by simp [f]
  have hInner : (∫ θ in -Real.pi..Real.pi, ∫ φ in -Real.pi..Real.pi, max 0 (Real.cos φ - Real.cos θ)) =
      ∫ θ in -Real.pi..Real.pi, 2*f θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact integral_cos_sub_cos_positivePart_neg_pi_pi hθ
  have hf' : Continuous (fun θ : ℝ ↦ 2*f θ) := continuous_const.mul hf
  rw [hInner, integral_neg_pi_pi_eq_twice_of_even hf' he, intervalIntegral.integral_const_mul]
  have hAbs : (∫ θ in (0 : ℝ)..Real.pi, f θ) = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ - θ*Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    simp [f, abs_of_nonneg hθ.1]
  rw [hAbs]
  have hD (θ : ℝ) : HasDerivAt (fun x ↦ 2 - 2*Real.cos x - x*Real.sin x)
      (Real.sin θ - θ*Real.cos θ) θ := by
    convert (hasDerivAt_const θ (2 : ℝ)).sub ((Real.hasDerivAt_cos θ).const_mul 2) |>.sub
      ((hasDerivAt_id θ).mul (Real.hasDerivAt_sin θ)) using 1 <;> first | (funext x; rfl) | (simp [id] <;> ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hD x)
    ((Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).intervalIntegrable 0 Real.pi)
  rw [h]
  simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, mul_zero, mul_one, sub_zero]
  ring

end NHBandPoisson
