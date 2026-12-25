module

public import NHBandPoisson.PinnedRingGibbsBoundedWidthTightness

/-! Increasing the logarithmic clipping radius makes the comparison
error negligible for observables bounded by any fixed power of the width. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem gibbsIncrementRadius_mul_cutoff_le
    {δ W L u c : ℝ} (hδ : 0 < δ) (hW : 0 < W) (hL : 0 ≤ L) (_hu : 0 ≤ u) (hc : 1 ≤ c) :
    gibbsIncrementRadius δ W L (c*u) ≤ Real.sqrt c * gibbsIncrementRadius δ W L u := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hC : 1 ≤ Real.sqrt c := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hc
  let a := 2*L/W
  let b := Real.sqrt (28*u/W)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : Real.sqrt (28*(c*u)/W) = Real.sqrt c*b := by
    rw [show 28*(c*u)/W = c*(28*u/W) by ring,Real.sqrt_mul hc₀]
  unfold gibbsIncrementRadius
  rw [he]
  change 1000*(a+Real.sqrt c*b)/δ ≤ Real.sqrt c*(1000*(a+b)/δ)
  rw [show Real.sqrt c*(1000*(a+b)/δ) = 1000*(Real.sqrt c*a+Real.sqrt c*b)/δ by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_left ha hC) le_rfl) (by norm_num)) hδ.le

set_option maxHeartbeats 7000000 in
theorem exists_eventually_integral_pinnedRingGibbs_le_for_polynomial_tests_with_rate
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1-δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L n*∑ i, |y.val i-z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*L n^2/W n ≤ B) (p : ℕ) :
    ∃ K > (0:ℝ), ∃ D ≥ (0:ℝ),
      ∀ᶠ n in atTop,
        let P := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) :
          Measure (RingIncrements (k n+1)))
        let Q := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) :
          Measure (RingIncrements (k n+1)))
        ∀ ψ : RingIncrements (k n+1) → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ (W n)^p) →
          |∫ y, ψ y ∂P| ≤ D*(W n)⁻¹ + K*Real.sqrt (∫ y, ψ y^2 ∂Q) := by
  let ℓ (n : ℕ) := k n+1
  let c : ℝ := ((p+2:ℕ):ℝ)
  let u₀ (n : ℕ) := 2*Real.log (W n)
  let r₀ (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (u₀ n)
  let T₀ (n : ℕ) := Real.sqrt (W n)*r₀ n
  let u (n : ℕ) := c*u₀ n
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (u n)
  let T (n : ℕ) := Real.sqrt (W n)*r n
  let e (n : ℕ) := 2*(ℓ n:ℝ)*Real.exp (-(u n))
  have hc : 1 ≤ c := by
    have h : (1:ℝ) ≤ (p:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    simpa [c] using h
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨hu₀,_,hr₀,hT₀,_,hgap⟩ := scoreCubeClippedRates_of_boundedWidth_varyingSlope
    hδ ℓ W L (fun n ↦ by dsimp [ℓ]; have := hk n; omega) hW hL hWidth hB hScale hSlope
  have hR : ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ Real.sqrt c*r₀ n := by
    filter_upwards [hu₀] with n hn
    exact ⟨by unfold r gibbsIncrementRadius u; positivity [hδ,hW n,hL n,hn],
      gibbsIncrementRadius_mul_cutoff_le hδ (hW n) (hL n) hn.le hc⟩
  obtain ⟨C,hC,hComp⟩ := exists_integral_and_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_clipping hδ hδ'
  let K := Real.exp (16*C*(A+B))
  let D := 4*A+2*K*Real.sqrt (2*A)
  let d (n : ℕ) := D*(W n)⁻¹
  refine ⟨K,Real.exp_pos _,D,by dsimp [D]; positivity,?_⟩
  have hrSmall : ∀ᶠ n in atTop, 2*r n ≤ 1 := by
    have h := hr₀.const_mul (2*Real.sqrt c)
    rw [mul_zero] at h
    filter_upwards [hR,h.eventually (Iio_mem_nhds zero_lt_one)] with n hRn hn
    exact (mul_le_mul_of_nonneg_left hRn.2 (by norm_num)).trans
      (by simpa only [mul_assoc] using hn.le)
  have hTSmall : ∀ᶠ n in atTop, 16*C*(T n)^3/W n ≤ 1 := by
    have h := hT₀.const_mul (16*C*(Real.sqrt c)^3)
    rw [mul_zero] at h
    filter_upwards [hR,h.eventually (Iio_mem_nhds zero_lt_one)] with n hRn hn
    have h₀ : 0 ≤ T n := mul_nonneg (Real.sqrt_nonneg _) hRn.1
    have hLe : T n ≤ Real.sqrt c*T₀ n := by
      rw [show Real.sqrt c*T₀ n = Real.sqrt (W n)*(Real.sqrt c*r₀ n) by dsimp [T₀]; ring]
      exact mul_le_mul_of_nonneg_left hRn.2 (Real.sqrt_nonneg _)
    have hb := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hLe 3) (by positivity : 0 ≤ 16*C)) (hW n).le
    refine hb.trans ?_
    rw [mul_pow,← mul_assoc, mul_div_assoc]
    exact hn.le
  filter_upwards [hBulk,hu₀,hgap,hrSmall,hTSmall,hScale,hSlope,hWidth.eventually_ge_atTop 1]
    with n hqB hun hgapn hrn hTn hSn hLn hWn
  let J := Real.exp (16*C*((ℓ n:ℝ)/W n+(ℓ n:ℝ)*L n^2/W n))
  have hJ : J ≤ K := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add hSn hLn) (by positivity))
  have hUn : 0 < u n := mul_pos hc₀ hun
  have hCmp := (hComp (hq n) hqB (hW n) (hL n) hgapn hUn (k n) (hk n)
    (H n) (hH n) (hLip n) (hFin n) hrn hTn).1
  let w := W n
  let b := w^(p+1)
  have hw : 0 < w := hW n
  have hb : 0 < b := pow_pos hw _
  have hb₁ : 1 ≤ b := one_le_pow₀ hWn
  have heq : e n = 2*(ℓ n:ℝ)/(w^2)^(p+2) := by
    unfold e u u₀ c
    rw [Real.exp_neg,Real.exp_nat_mul,
      show (2:ℝ) = ((2:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log hw]
    rfl
  have hBW : w^(p+2) = w*b := by dsimp [b]; rw [pow_succ,mul_comm]
  have hE : e n ≤ 2*A/b^2 := by
    rw [heq,← pow_mul,Nat.mul_comm 2 (p+2),pow_mul,hBW,mul_pow]
    have hLw : (ℓ n:ℝ) ≤ A*w := (div_le_iff₀ hw).mp hSn
    calc
      _ ≤ (2*(A*w))/(w^2*b^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLw (by norm_num)) (by positivity)
      _ = 2*A/(w*b^2) := by field_simp [hw.ne',hb.ne']
      _ ≤ 2*A/b^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hb)
        (le_mul_of_one_le_left (sq_nonneg b) hWn)
  have hEb : e n ≤ 2*A/b := hE.trans
    (div_le_div_of_nonneg_left (by positivity) hb (by nlinarith [mul_le_mul_of_nonneg_left hb₁ hb.le]))
  have hSqrt : Real.sqrt (e n) ≤ Real.sqrt (2*A)/b := by
    refine (Real.sqrt_le_sqrt hE).trans_eq ?_
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq hb.le]
  have hCancel : w^p/b = w⁻¹ := by
    dsimp only [b]
    rw [pow_succ]
    field_simp [hw.ne',pow_ne_zero _ hw.ne']
  intro P Q ψ hψ hψB
  have h := (hCmp ψ hψ (w^p) (pow_nonneg hw.le _) hψB).1
  have hError : 2*w^p*(e n+J*Real.sqrt (e n)) ≤ d n := by
    have hE₁ : w^p*e n ≤ (2*A)*w⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hEb (pow_nonneg hw.le _)).trans_eq ?_
      rw [show w^p*(2*A/b) = (2*A)*(w^p/b) by ring,hCancel]
    have hE₂ : w^p*Real.sqrt (e n) ≤ Real.sqrt (2*A)*w⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hSqrt (pow_nonneg hw.le _)).trans_eq ?_
      rw [show w^p*(Real.sqrt (2*A)/b) = Real.sqrt (2*A)*(w^p/b) by ring,hCancel]
    have hMul : J*(w^p*Real.sqrt (e n)) ≤ K*(Real.sqrt (2*A)*w⁻¹) :=
      mul_le_mul hJ hE₂ (by positivity) (Real.exp_nonneg _)
    unfold d D
    change _ ≤ (4*A+2*K*Real.sqrt (2*A))*w⁻¹
    nlinarith only [hE₁,hMul]
  exact h.trans (add_le_add hError (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _)))

theorem exists_eventually_integral_pinnedRingGibbs_le_for_polynomial_tests
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1-δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L n*∑ i, |y.val i-z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*L n^2/W n ≤ B) (p : ℕ) :
    ∃ K > (0:ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let P := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) :
          Measure (RingIncrements (k n+1)))
        let Q := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) :
          Measure (RingIncrements (k n+1)))
        ∀ ψ : RingIncrements (k n+1) → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ (W n)^p) →
          |∫ y, ψ y ∂P| ≤ d n + K*Real.sqrt (∫ y, ψ y^2 ∂Q) := by
  obtain ⟨K,hK,D,_,h⟩ := exists_eventually_integral_pinnedRingGibbs_le_for_polynomial_tests_with_rate
    q hq hδ hδ' hBulk k hk W L hW hL hWidth H hH hLip hFin hA hB hScale hSlope p
  refine ⟨K,hK,fun n ↦ D*(W n)⁻¹,?_,h⟩
  simpa only [Function.comp_def,mul_zero] using (tendsto_inv_atTop_zero.comp hWidth).const_mul D

end NHBandPoisson
