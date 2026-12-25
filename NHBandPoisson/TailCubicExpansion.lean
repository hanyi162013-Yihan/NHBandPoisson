module

public import NHBandPoisson.TailQuadraticExpansion

/-! A Lipschitz second derivative of the density controls the error in the
cubic expansion of a shifted tail by a constant times the fourth power. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

private theorem abs_sub_right_le_of_mem_uIoc {a b t : ℝ} (ht : t ∈ Ι a b) :
    |t-b| ≤ |b-a| := by
  rcases le_total a b with hab | hba
  · rw [uIoc_of_le hab] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith [ht.1]
  · rw [uIoc_of_ge hba] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le),abs_of_nonpos (sub_nonpos.mpr hba)]
    linarith [ht.2]

private theorem integral_sub_right_pow (a b : ℝ) (k : ℕ) :
    (∫ t in a..b, (t-b)^k) = -(a-b)^(k+1)/(k+1:ℕ) := by
  have hDeriv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ (u-b)^(k+1)/(k+1:ℕ)) ((t-b)^k) t := by
    have h := (((hasDerivAt_id' t).sub_const b).pow (k+1)).div_const ((k+1:ℕ):ℝ)
    convert h using 1
    push_cast
    simp only [Nat.add_sub_cancel, mul_one]
    have hpos : (0:ℝ) < (k:ℝ)+1 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hDeriv x)
    (((continuous_id.sub continuous_const).pow k).intervalIntegrable _ _)]
  simp only [sub_self,pow_succ,mul_zero,zero_div,zero_sub,neg_div]

set_option maxHeartbeats 1500000 in
theorem abs_tail_difference_sub_cubic_le
    {A : Measure ℝ} {g D H : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hLip : ∀ s t, |H s-H t| ≤ K*|s-t|)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t)
    (a b : ℝ) :
    |A.real (Ioi a)-A.real (Ioi b)-(b-a)*g b+(b-a)^2*D b/2-(b-a)^3*H b/6| ≤
      K*|b-a|^4 := by
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt
  have hHc : Continuous H := by
    have h : LipschitzWith K.toNNReal H := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.coe_toNNReal _ hK,Real.dist_eq,Real.dist_eq]
      exact hLip s t
    exact h.continuous
  let R (t : ℝ) := D t-D b-(t-b)*H b
  have hR (t : ℝ) : |R t| ≤ K*|t-b|^2 := by
    have h := abs_intervalIntegral_sub_mul_le_of_lipschitz hK hLip t b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hH x) (hHc.intervalIntegrable _ _)] at h
    change |D t-D b-(t-b)*H b| ≤ _
    rw [show D t-D b-(t-b)*H b = -(D b-D t-(b-t)*H b) by ring,abs_neg,abs_sub_comm t b,
      sq_abs]
    exact h
  let J (t : ℝ) := g t-g b-(t-b)*D b-(t-b)^2*H b/2
  have hJ (t : ℝ) : |J t| ≤ K*|t-b|^3 := by
    have hDeriv (s : ℝ) : HasDerivAt J (R s) s := by
      have hlin := ((hasDerivAt_id' s).sub_const b).mul_const (D b)
      have hsq := ((((hasDerivAt_id' s).sub_const b).pow 2).mul_const (H b)).div_const 2
      convert (((hD s).sub_const (g b)).sub hlin).sub hsq using 1
      simp only [R, Nat.reduceSubDiff, Nat.cast_ofNat, pow_one, mul_one]
      ring
    have hRc : Continuous R := by unfold R; fun_prop
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := R) (a := t) (b := b) (C := K*|b-t|^2) fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hR s).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_right_le_of_mem_uIoc hs) 2) hK)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hDeriv x)
      (hRc.intervalIntegrable _ _),Real.norm_eq_abs] at h
    have he : J b = 0 := by unfold J; simp
    rw [he,zero_sub,abs_neg,abs_sub_comm b t] at h
    exact h.trans_eq (by ring)
  let p (t : ℝ) := (t-b)*D b
  let q (t : ℝ) := (t-b)^2*H b/2
  have hp : Continuous p := by unfold p; fun_prop
  have hq : Continuous q := by unfold q; fun_prop
  have hIntP : (∫ t in a..b, p t) = -(b-a)^2*D b/2 := by
    unfold p
    rw [intervalIntegral.integral_mul_const,
      show (∫ t in a..b, (t-b)) = -(a-b)^2/2 by
        simpa only [pow_one,Nat.reduceAdd,Nat.cast_ofNat] using integral_sub_right_pow a b 1]
    ring
  have hIntQ : (∫ t in a..b, q t) = (b-a)^3*H b/6 := by
    unfold q
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
      show (∫ t in a..b, (t-b)^2) = -(a-b)^3*3⁻¹ by
        simpa only [Nat.reduceAdd,Nat.cast_ofNat,div_eq_mul_inv] using integral_sub_right_pow a b 2]
    ring
  have hEq : (∫ t in a..b, J t) =
      A.real (Ioi a)-A.real (Ioi b)-(b-a)*g b+(b-a)^2*D b/2-(b-a)^3*H b/6 := by
    change (∫ t in a..b, g t-g b-p t-q t) = _
    have hg' : IntervalIntegrable (fun t ↦ g t-g b) volume a b :=
      (hg.sub (continuous_const : Continuous (fun _ : ℝ ↦ g b))).intervalIntegrable a b
    rw [intervalIntegral.integral_sub (hg'.sub (hp.intervalIntegrable _ _)) (hq.intervalIntegrable _ _),
      intervalIntegral.integral_sub hg' (hp.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
      ← hTail, intervalIntegral.integral_const, smul_eq_mul, hIntP, hIntQ]
    ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := J) (a := a) (b := b)
    (C := K*|b-a|^3) fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact (hJ s).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_right_le_of_mem_uIoc hs) 3) hK)
  rw [Real.norm_eq_abs,hEq] at h
  exact h.trans_eq (by ring)

end NHBandPoisson
