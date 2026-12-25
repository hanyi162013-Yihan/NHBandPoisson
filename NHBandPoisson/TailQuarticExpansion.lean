module

public import NHBandPoisson.TailCubicExpansion
public import NHBandPoisson.IndependentDensityShiftDerivative

/-! A density with Lipschitz third derivative gives a fourth-order
tail expansion with an error bounded by the fifth power of the shift. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

private theorem abs_primitive_le_of_derivative_pow
    {R S : ℝ → ℝ} {b K : ℝ} {k : ℕ} (hK : 0 ≤ K)
    (hS : Continuous S) (hD : ∀ t, HasDerivAt R (S t) t)
    (hR : R b = 0) (hE : ∀ t, |S t| ≤ K*|t-b|^k) (a : ℝ) :
    |R a| ≤ K*|a-b|^(k+1) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := S) (a := a) (b := b) (C := K*|b-a|^k) fun t ht ↦ by
      rw [Real.norm_eq_abs]
      refine (hE t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ k) hK)
      rcases le_total a b with hab | hba
      · rw [uIoc_of_le hab] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonneg (sub_nonneg.mpr hab)]
        linarith [ht.1]
      · rw [uIoc_of_ge hba] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le),abs_of_nonpos (sub_nonpos.mpr hba)]
        linarith [ht.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t) (hS.intervalIntegrable _ _),
    hR,zero_sub,Real.norm_eq_abs,abs_neg,abs_sub_comm b a] at h
  exact h.trans_eq (by rw [pow_succ,mul_assoc])

set_option maxHeartbeats 1500000 in
theorem abs_tail_difference_sub_quartic_le
    {A : Measure ℝ} {g D H J : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hJ : ∀ t, HasDerivAt H (J t) t) (hLip : ∀ s t, |J s-J t| ≤ K*|s-t|)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t)
    (a b : ℝ) :
    |A.real (Ioi a)-A.real (Ioi b)-(b-a)*g b+(b-a)^2*D b/2-(b-a)^3*H b/6+
      (b-a)^4*J b/24| ≤ K*|b-a|^5 := by
  let G (t : ℝ) := 1-A.real (Ioi t)
  let R₀ (t : ℝ) := G t-G b-(t-b)*g b-(t-b)^2*D b/2-(t-b)^3*H b/6-(t-b)^4*J b/24
  let R₁ (t : ℝ) := g t-g b-(t-b)*D b-(t-b)^2*H b/2-(t-b)^3*J b/6
  let R₂ (t : ℝ) := D t-D b-(t-b)*H b-(t-b)^2*J b/2
  let R₃ (t : ℝ) := H t-H b-(t-b)*J b
  let R₄ (t : ℝ) := J t-J b
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  have hJc : Continuous J := by
    have h : LipschitzWith K.toNNReal J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.coe_toNNReal _ hK,Real.dist_eq,Real.dist_eq]
      exact hLip s t
    exact h.continuous
  have h₄ : Continuous R₄ := hJc.sub continuous_const
  have h₃ (t : ℝ) : HasDerivAt R₃ (R₄ t) t := by
    have hlin := ((hasDerivAt_id' t).sub_const b).mul_const (J b)
    convert ((hJ t).sub_const (H b)).sub hlin using 1
    simp only [R₄,one_mul]
  have h₂ (t : ℝ) : HasDerivAt R₂ (R₃ t) t := by
    have hlin := ((hasDerivAt_id' t).sub_const b).mul_const (H b)
    have hsq := ((((hasDerivAt_id' t).sub_const b).pow 2).mul_const (J b)).div_const 2
    convert (((hH t).sub_const (D b)).sub hlin).sub hsq using 1
    simp only [R₃,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    ring
  have h₁ (t : ℝ) : HasDerivAt R₁ (R₂ t) t := by
    have hlin := ((hasDerivAt_id' t).sub_const b).mul_const (D b)
    have hsq := ((((hasDerivAt_id' t).sub_const b).pow 2).mul_const (H b)).div_const 2
    have hcub := ((((hasDerivAt_id' t).sub_const b).pow 3).mul_const (J b)).div_const 6
    convert ((((hD t).sub_const (g b)).sub hlin).sub hsq).sub hcub using 1
    simp only [R₂,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    ring
  have h₀ (t : ℝ) : HasDerivAt R₀ (R₁ t) t := by
    have hG : HasDerivAt G (g t) t := hasDerivAt_cdf_of_tail_integral hg hTail t
    have hlin := ((hasDerivAt_id' t).sub_const b).mul_const (g b)
    have hsq := ((((hasDerivAt_id' t).sub_const b).pow 2).mul_const (D b)).div_const 2
    have hcub := ((((hasDerivAt_id' t).sub_const b).pow 3).mul_const (H b)).div_const 6
    have hfour := ((((hasDerivAt_id' t).sub_const b).pow 4).mul_const (J b)).div_const 24
    convert (((((hG.sub_const (G b)).sub hlin).sub hsq).sub hcub).sub hfour) using 1
    simp only [R₁,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    ring
  have hb₃ : R₃ b = 0 := by simp [R₃]
  have hb₂ : R₂ b = 0 := by simp [R₂]
  have hb₁ : R₁ b = 0 := by simp [R₁]
  have hb₀ : R₀ b = 0 := by simp [R₀]
  have hR₃ : Continuous R₃ := continuous_iff_continuousAt.mpr fun t ↦ (h₃ t).continuousAt
  have hR₂ : Continuous R₂ := continuous_iff_continuousAt.mpr fun t ↦ (h₂ t).continuousAt
  have hR₁ : Continuous R₁ := continuous_iff_continuousAt.mpr fun t ↦ (h₁ t).continuousAt
  have hE₃ := abs_primitive_le_of_derivative_pow hK h₄ h₃ hb₃
    (k:=1) (fun t ↦ by simpa only [pow_one] using hLip t b)
  have hE₂ := abs_primitive_le_of_derivative_pow hK hR₃ h₂ hb₂ hE₃
  have hE₁ := abs_primitive_le_of_derivative_pow hK hR₂ h₁ hb₁ hE₂
  have hE₀ := abs_primitive_le_of_derivative_pow hK hR₁ h₀ hb₀ hE₁ a
  have he : -R₀ a =
      A.real (Ioi a)-A.real (Ioi b)-(b-a)*g b+(b-a)^2*D b/2-(b-a)^3*H b/6+(b-a)^4*J b/24 := by
    unfold R₀ G
    ring
  rw [← he,abs_neg,abs_sub_comm b a]
  exact hE₀

end NHBandPoisson
