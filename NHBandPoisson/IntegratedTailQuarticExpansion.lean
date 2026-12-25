module

public import NHBandPoisson.IntegratedTaylorPrimitive
public import NHBandPoisson.IndependentDensityShiftDerivative
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A linear L¹ translation bound for the third density derivative
gives an integrated fifth-power remainder in the quartic tail expansion. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

set_option maxHeartbeats 2500000 in
theorem integrable_and_integral_abs_tail_quartic_remainder_le
    {A : Measure ℝ} {g D H J : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hJ : ∀ t, HasDerivAt H (J t) t) (hJC : Continuous J)
    (hJL : IntegrableTranslationBound J L)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t) (d : ℝ) :
    let R (x : ℝ) := A.real (Ioi (x-d))-A.real (Ioi x)-d*g x+d^2*D x/2-d^3*H x/6+d^4*J x/24
    Integrable R ∧ (∫ x, |R x|) ≤ L*|d|^5 := by
  let T (x : ℝ) := A.real (Ioi x)
  let R₀ (x u : ℝ) := T (x-u)-T x-u*g x+u^2*D x/2-u^3*H x/6+u^4*J x/24
  let R₁ (x u : ℝ) := g (x-u)-g x+u*D x-u^2*H x/2+u^3*J x/6
  let R₂ (x u : ℝ) := D (x-u)-D x+u*H x-u^2*J x/2
  let R₃ (x u : ℝ) := H (x-u)-H x+u*J x
  let R₄ (x u : ℝ) := J (x-u)-J x
  have hgC : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hDC : Continuous D := continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt
  have hHC : Continuous H := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  have hT (t : ℝ) : HasDerivAt T (-g t) t := by
    refine ((hasDerivAt_cdf_of_tail_integral hgC hTail t).const_sub 1).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    unfold T
    ring
  have hShift {F F' : ℝ → ℝ} (h : ∀ t, HasDerivAt F (F' t) t) (x u : ℝ) :
      HasDerivAt (fun d ↦ F (x-d)) (-(F' (x-u))) u := by
    have hh := (h (x-u)).comp u ((hasDerivAt_id' u).const_sub x)
    simpa only [Function.comp_def,mul_neg,mul_one] using hh
  have h₃ (x u : ℝ) : HasDerivAt (R₃ x) (-R₄ x u) u := by
    have hlin := (hasDerivAt_id' u).mul_const (J x)
    convert ((hShift hJ x u).sub_const (H x)).add hlin using 1
    simp only [R₄,one_mul]
    ring
  have h₂ (x u : ℝ) : HasDerivAt (R₂ x) (-R₃ x u) u := by
    have hlin := (hasDerivAt_id' u).mul_const (H x)
    have hsq := (((hasDerivAt_id' u).pow 2).mul_const (J x)).div_const 2
    convert (((hShift hH x u).sub_const (D x)).add hlin).sub hsq using 1
    simp only [R₃,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    ring
  have h₁ (x u : ℝ) : HasDerivAt (R₁ x) (-R₂ x u) u := by
    have hlin := (hasDerivAt_id' u).mul_const (D x)
    have hsq := (((hasDerivAt_id' u).pow 2).mul_const (H x)).div_const 2
    have hcube := (((hasDerivAt_id' u).pow 3).mul_const (J x)).div_const 6
    convert ((((hShift hD x u).sub_const (g x)).add hlin).sub hsq).add hcube using 1
    simp only [R₂,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    ring
  have h₀ (x u : ℝ) : HasDerivAt (R₀ x) (R₁ x u) u := by
    have hlin := (hasDerivAt_id' u).mul_const (g x)
    have hsq := (((hasDerivAt_id' u).pow 2).mul_const (D x)).div_const 2
    have hcube := (((hasDerivAt_id' u).pow 3).mul_const (H x)).div_const 6
    have hfour := (((hasDerivAt_id' u).pow 4).mul_const (J x)).div_const 24
    convert (((((hShift hT x u).sub_const (T x)).sub hlin).add hsq).sub hcube).add hfour using 1
    simp only [R₁,neg_neg,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    ring
  have hR4C : Continuous (fun p : ℝ × ℝ ↦ -R₄ p.2 p.1) := by unfold R₄; fun_prop
  have hR3C : Continuous (fun p : ℝ × ℝ ↦ -R₃ p.2 p.1) := by unfold R₃; fun_prop
  have hR2C : Continuous (fun p : ℝ × ℝ ↦ -R₂ p.2 p.1) := by unfold R₂; fun_prop
  have hR1C : Continuous (fun p : ℝ × ℝ ↦ R₁ p.2 p.1) := by unfold R₁; fun_prop
  have hR4I (u : ℝ) : Integrable (fun x ↦ -R₄ x u) :=
    ((integrable_translate_real hJL.integrable u).sub hJL.integrable).neg
  have hR4B (u : ℝ) : (∫ x, |-R₄ x u|) ≤ L*|u|^1 := by
    simpa only [R₄,abs_neg,sub_zero,pow_one] using hJL.bound u 0
  have hR3 :=
    integrable_and_integral_abs_primitive_le_of_integral_abs_derivative_bound hL (R := R₃)
      (by intro x; simp [R₃]) h₃
      (fun x ↦ hR4C.comp (continuous_id.prodMk continuous_const)) hR4C.measurable hR4I hR4B
  have hR2 :=
    integrable_and_integral_abs_primitive_le_of_integral_abs_derivative_bound hL (R := R₂)
      (by intro x; simp [R₂]) h₂
      (fun x ↦ hR3C.comp (continuous_id.prodMk continuous_const)) hR3C.measurable
      (fun u ↦ (hR3 u).1.neg) (fun u ↦ by simpa only [abs_neg] using (hR3 u).2)
  have hR1 :=
    integrable_and_integral_abs_primitive_le_of_integral_abs_derivative_bound hL (R := R₁)
      (by intro x; simp [R₁]) h₁
      (fun x ↦ hR2C.comp (continuous_id.prodMk continuous_const)) hR2C.measurable
      (fun u ↦ (hR2 u).1.neg) (fun u ↦ by simpa only [abs_neg] using (hR2 u).2)
  exact integrable_and_integral_abs_primitive_le_of_integral_abs_derivative_bound hL (R := R₀)
    (by intro x; simp [R₀]) h₀
    (fun x ↦ hR1C.comp (continuous_id.prodMk continuous_const)) hR1C.measurable
    (fun u ↦ (hR1 u).1) (fun u ↦ (hR1 u).2) d

end NHBandPoisson
