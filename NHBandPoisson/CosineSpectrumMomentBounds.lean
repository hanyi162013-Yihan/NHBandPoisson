module

public import NHBandPoisson.CriticalRingFourierBelowHalfOrder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A linear cosine covariance drop controls the truncated second
frequency moment and the total high-frequency tail. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def cosineFrequencyDrop (j : ℤ) (t : ℝ) : ℝ :=
  1-Real.cos (2*Real.pi*(j:ℝ)*t)

theorem cosineFrequencyDrop_nonneg (j : ℤ) (t : ℝ) : 0 ≤ cosineFrequencyDrop j t :=
  sub_nonneg.mpr (Real.cos_le_one _)

theorem cosineFrequencyDrop_le_two (j : ℤ) (t : ℝ) : cosineFrequencyDrop j t ≤ 2 := by
  unfold cosineFrequencyDrop
  linarith only [Real.neg_one_le_cos (2*Real.pi*(j:ℝ)*t)]

theorem continuous_cosineFrequencyDrop (j : ℤ) : Continuous (cosineFrequencyDrop j) :=
  continuous_const.sub (Real.continuous_cos.comp (continuous_id.const_mul _))

theorem abs_intCast_real_eq_natAbs (j : ℤ) : |(j:ℝ)| = (j.natAbs:ℝ) := by
  rw [← Int.cast_abs]
  simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ ↦ (z:ℝ)) (Int.natCast_natAbs j)).symm

theorem sum_sq_frequency_le_of_cosineDrop_linear {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {D : ℝ → ℝ}
    (hSeries : ∀ t : ℝ, HasSum (fun j : ℤ ↦ cosineFrequencyDrop j t*w j) (D t))
    {B : ℝ} (hDrop : ∀ t ∈ Icc (0:ℝ) 1, D t ≤ B*t)
    {N : ℕ} (hN : 0 < N) (s : Finset ℤ) (hs : ∀ j ∈ s, j.natAbs ≤ N) :
    (∑ j ∈ s, (j:ℝ)^2*w j) ≤ B*(N:ℝ)/4 := by
  let n := (N:ℝ)
  let t := (2*n)⁻¹
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hn₁ : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (by nlinarith only [hn₁])⟩
  have hCos (j : ℤ) (hj : j ∈ s) : 2/n^2*(j:ℝ)^2 ≤ cosineFrequencyDrop j t := by
    let x := 2*Real.pi*(j:ℝ)*t
    have hJ : |(j:ℝ)| ≤ n := by
      rw [abs_intCast_real_eq_natAbs]
      dsimp [n]
      exact_mod_cast hs j hj
    have hX : |x| ≤ Real.pi := by
      have he : x = Real.pi*(j:ℝ)/n := by dsimp [x,t]; field_simp [hn.ne']
      rw [he,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hn,div_le_iff₀ hn]
      exact mul_le_mul_of_nonneg_left hJ Real.pi_pos.le
    have h := Real.cos_le_one_sub_mul_cos_sq hX
    have he : (2/Real.pi^2)*x^2 = 2/n^2*(j:ℝ)^2 := by
      dsimp [x,t]
      field_simp [Real.pi_pos.ne',hn.ne']
    rw [he] at h
    dsimp only [cosineFrequencyDrop,x] at h ⊢
    linarith only [h]
  have h := hSeries t
  have hA : 2/n^2*(∑ j ∈ s, (j:ℝ)^2*w j) ≤ B*t := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ s, cosineFrequencyDrop j t*w j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCos j hj) (hw j)
      _ ≤ D t := h.tsum_eq ▸ h.summable.sum_le_tsum s
        (fun j _ ↦ mul_nonneg (cosineFrequencyDrop_nonneg j t) (hw j))
      _ ≤ _ := hDrop t ht
  apply (le_of_mul_le_mul_left · (by positivity : 0 < 2/n^2))
  refine hA.trans_eq ?_
  dsimp [t]
  field_simp [hn.ne']
  ring

theorem integral_cosineFrequencyDrop (j : ℤ) (hj : j ≠ 0) (r : ℝ) :
    (∫ t in 0..r, cosineFrequencyDrop j t) =
      r-Real.sin (2*Real.pi*(j:ℝ)*r)/(2*Real.pi*(j:ℝ)) := by
  let c := 2*Real.pi*(j:ℝ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (by exact_mod_cast hj)
  have hC : Continuous (fun t : ℝ ↦ Real.cos (c*t)) :=
    Real.continuous_cos.comp (continuous_id.const_mul c)
  have hDer (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.sin (c*t)/c) (Real.cos (c*t)) t := by
    have h := ((Real.hasDerivAt_sin (c*t)).comp t ((hasDerivAt_id t).const_mul c)).div_const c
    simpa only [Function.comp_apply,mul_one,mul_div_cancel_right₀ _ hc] using h
  unfold cosineFrequencyDrop
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1:ℝ)))
    (hC.intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hDer t) (hC.intervalIntegrable _ _)]
  simp [c]

theorem sum_frequency_tail_le_of_cosineDrop_linear {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {D : ℝ → ℝ}
    (hSeries : ∀ t : ℝ, HasSum (fun j : ℤ ↦ cosineFrequencyDrop j t*w j) (D t))
    {B : ℝ} (hDrop : ∀ t ∈ Icc (0:ℝ) 1, D t ≤ B*t)
    {N : ℕ} (hN : 0 < N) (s : Finset ℤ) (hs : ∀ j ∈ s, N ≤ j.natAbs) :
    (∑ j ∈ s, w j) ≤ B/(N:ℝ) := by
  let r := (N:ℝ)⁻¹
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hr : 0 < r := inv_pos.mpr hn
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hHalf (j : ℤ) (hj : j ∈ s) : r/2 ≤ ∫ t in 0..r, cosineFrequencyDrop j t := by
    have hjN : (N:ℝ) ≤ |(j:ℝ)| := by rw [abs_intCast_real_eq_natAbs]; exact_mod_cast hs j hj
    have hj₀ : j ≠ 0 := fun he ↦ by simpa [he] using (hN.trans_le (hs j hj))
    let c := 2*Real.pi*(j:ℝ)
    have hC : 2*(N:ℝ) ≤ |c| := by
      dsimp [c]
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_pos Real.pi_pos]
      have h := mul_le_mul_of_nonneg_left hjN (by positivity : 0 ≤ 2*Real.pi)
      have hπ : 1 < Real.pi := by linarith only [Real.two_le_pi]
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr hπ.le) hn.le]
    have hCi := (inv_le_inv₀ ((by positivity : 0 < 2*(N:ℝ)).trans_le hC)
      (by positivity : 0 < 2*(N:ℝ))).mpr hC
    have hInv : |c|⁻¹ ≤ r/2 := hCi.trans_eq (by dsimp [r]; field_simp [hn.ne'])
    have hSin : Real.sin (c*r)/c ≤ r/2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_div]
      exact (div_le_div_of_nonneg_right (abs_le.mpr
        ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (abs_nonneg _)).trans
        (by rw [one_div]; exact hInv)
    rw [integral_cosineFrequencyDrop j hj₀ r]
    change r/2 ≤ r-Real.sin (c*r)/c
    linarith only [hSin]
  let F (t : ℝ) := ∑ j ∈ s, cosineFrequencyDrop j t*w j
  have hF : Continuous F := continuous_finsetSum _ fun j _ ↦ (continuous_cosineFrequencyDrop j).mul_const _
  have hMono : (∫ t in 0..r, F t) ≤ ∫ t in 0..r, B*t := by
    have hB : Continuous (fun t : ℝ ↦ B*t) := continuous_id.const_mul _
    apply intervalIntegral.integral_mono_on hr.le (hF.intervalIntegrable _ _) (hB.intervalIntegrable _ _)
    intro t ht
    have h := hSeries t
    refine (h.summable.sum_le_tsum s (fun j _ ↦ mul_nonneg (cosineFrequencyDrop_nonneg j t) (hw j))).trans ?_
    rw [h.tsum_eq]
    exact hDrop t ⟨ht.1,ht.2.trans hr₁⟩
  have hL : (r/2)*(∑ j ∈ s, w j) ≤ ∫ t in 0..r, F t := by
    unfold F
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦
      ((continuous_cosineFrequencyDrop j).mul_const (w j)).intervalIntegrable _ _),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hHalf j hj) (hw j)
  have hB := hL.trans hMono
  rw [intervalIntegral.integral_const_mul,integral_id] at hB
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hB
  apply (le_of_mul_le_mul_left · (by positivity : 0 < r/2))
  exact hB.trans_eq (by dsimp [r]; field_simp [hn.ne'])

theorem tsum_frequency_tail_le_of_cosineDrop_linear {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hwS : Summable w) {D : ℝ → ℝ}
    (hSeries : ∀ t : ℝ, HasSum (fun j : ℤ ↦ cosineFrequencyDrop j t*w j) (D t))
    {B : ℝ} (hDrop : ∀ t ∈ Icc (0:ℝ) 1, D t ≤ B*t) {N : ℕ} (hN : 0 < N) :
    (∑' j : ℤ, if N < j.natAbs then w j else 0) ≤ B/(N:ℝ) := by
  let V (j : ℤ) := if N < j.natAbs then w j else 0
  have hV₀ (j : ℤ) : 0 ≤ V j := by
    by_cases h : N < j.natAbs <;> simp [V,h,hw j]
  have hVLe (j : ℤ) : V j ≤ w j := by
    by_cases h : N < j.natAbs <;> simp [V,h,hw j]
  have hV : Summable V := hwS.of_nonneg_of_le hV₀ hVLe
  apply hV.tsum_le_of_sum_le
  intro s
  rw [← Finset.sum_filter]
  exact sum_frequency_tail_le_of_cosineDrop_linear hw hSeries hDrop hN _
    (fun j hj ↦ (Finset.mem_filter.mp hj).2.le)

end NHBandPoisson
