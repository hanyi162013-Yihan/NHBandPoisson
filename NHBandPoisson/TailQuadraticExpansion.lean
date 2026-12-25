module

public import NHBandPoisson.IndependentCenteredShiftTailError
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrating a density with a Lipschitz derivative gives a tail
expansion through the quadratic term, with a cubic remainder. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

theorem abs_tail_difference_sub_quadratic_le
    {A : Measure ℝ} {g D : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hD : ∀ t, HasDerivAt g (D t) t)
    (hLip : ∀ s t, |D s-D t| ≤ K*|s-t|)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t)
    (a b : ℝ) :
    |A.real (Ioi a)-A.real (Ioi b) - (b-a)*g b + (b-a)^2*D b/2| ≤ K*|b-a|^3 := by
  have hGc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hC : Continuous D := by
    have h : LipschitzWith K.toNNReal D := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
      exact hLip s t
    exact h.continuous
  have hE (t : ℝ) : |g t-g b-(t-b)*D b| ≤ K*(b-t)^2 := by
    have h := abs_intervalIntegral_sub_mul_le_of_lipschitz hK hLip t b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hD x) (hC.intervalIntegrable _ _)] at h
    have he : g t-g b-(t-b)*D b = -(g b-g t-(b-t)*D b) := by ring
    rwa [he, abs_neg]
  let H (t : ℝ) := g t - g b - (t-b)*D b
  have hLin : (∫ t in a..b, (t-b)*D b) = -(b-a)^2 * D b / 2 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun t : ℝ ↦ t) (g := fun _ ↦ b)
        (continuous_id.intervalIntegrable a b) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have he :
      (∫ t in a..b, H t) =
        A.real (Ioi a)-A.real (Ioi b) - (b-a)*g b + (b-a)^2*D b/2 := by
    have hs : IntervalIntegrable (fun t ↦ g t-g b) volume a b :=
      (hGc.sub continuous_const).intervalIntegrable _ _
    have hℓ : IntervalIntegrable (fun t : ℝ ↦ (t-b)*D b) volume a b :=
      ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
    unfold H
    rw [intervalIntegral.integral_sub hs hℓ,
      intervalIntegral.integral_sub (g := fun _ : ℝ ↦ g b)
        (hGc.intervalIntegrable a b) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← hTail, hLin]
    ring
  have hBound : ‖∫ t in a..b, H t‖ ≤ (K*|b-a|^2)*|b-a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hE t).trans (mul_le_mul_of_nonneg_left ?_ hK)
    apply (sq_le_sq).mpr
    rcases le_total a b with hab | hba
    · rw [uIoc_of_le hab] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith [ht.1]
    · rw [uIoc_of_ge hba] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le), abs_abs, abs_of_nonpos (sub_nonpos.mpr hba)]
      linarith [ht.2]
  rw [Real.norm_eq_abs, he] at hBound
  exact hBound.trans_eq (by ring)

end NHBandPoisson
