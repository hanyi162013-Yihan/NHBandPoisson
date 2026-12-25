module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Integral form of the divided difference of the exponential. -/

public noncomputable section

open MeasureTheory
open scoped Interval

namespace NHBandPoisson

theorem exp_sub_exp_eq_sub_mul_integral (a b : ℝ) :
    Real.exp a - Real.exp b =
      (a - b) * ∫ s in (0:ℝ)..1, Real.exp (s*a+(1-s)*b) := by
  let F (s : ℝ) := Real.exp (s*a+(1-s)*b)
  have hF (s : ℝ) : HasDerivAt F ((a-b)*F s) s := by
    have h₁ := (hasDerivAt_id' s).mul_const a
    have h₂ := ((hasDerivAt_id' s).const_sub 1).mul_const b
    have h := (h₁.add h₂).exp
    change HasDerivAt F _ s at h
    change HasDerivAt F (F s * (1*a + -1*b)) s at h
    convert h using 1 <;> ring
  have hI : IntervalIntegrable (fun s ↦ (a-b)*F s) volume 0 1 :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hF s).continuousAt).const_mul (a-b) |>.intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s) hI
  rw [intervalIntegral.integral_const_mul] at h
  simpa [F] using h.symm

end NHBandPoisson
