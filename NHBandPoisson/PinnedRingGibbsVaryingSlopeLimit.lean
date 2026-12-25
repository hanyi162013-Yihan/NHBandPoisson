module

public import NHBandPoisson.GibbsScoreCubeVaryingSlopeRates
public import NHBandPoisson.PinnedRingGibbsClippedComparison

/-! The nonlinear ring comparison allows a width-dependent log slope. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5900000 in
theorem tendsto_tvDist_pinnedRingGibbsProbabilityLaw_of_varyingEnergyAndSlope
    {δ : ℝ} (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n)
    (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L n * ∑ i, |y.val i-z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ) * (L n + Real.log (W n)) ^ 2 / W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) : Measure (RingIncrements (k n+1)))
      (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n+1)))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hTV⟩ := exists_tvDist_pinnedRingGibbsProbabilityLaw_le_of_clipping
  obtain ⟨hR, hMoment, hTail, hGap⟩ :=
    scoreCubeClippedRates_of_varyingLogSlope hδ hC.le (fun n ↦ k n + 1)
      (fun n ↦ Nat.succ_le_succ (Nat.zero_le (k n))) W L hW hL hWidth hScale
  let u (n : ℕ) := 2*Real.log (W n)
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (u n)
  let a (n : ℕ) := 24*(W n*C*(2*r n)^2+L n)/(δ*Real.sqrt (W n))
  let e (n : ℕ) := 2*((k n+1:ℕ):ℝ)*Real.exp (-(u n))
  have hu : ∀ᶠ n in atTop, 0 ≤ u n := (hWidth.eventually_ge_atTop (Real.exp 1)).mono fun n hn ↦ by
    unfold u
    have h := Real.log_le_log (Real.exp_pos 1) hn
    rw [Real.log_exp] at h
    positivity [zero_le_one.trans h]

  have hExpArg : Tendsto (fun n ↦ 4*((k n+1:ℕ):ℝ)*(a n)^2) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(a n)^2) atTop (𝓝 0) := hMoment
    simpa only [mul_zero,mul_assoc] using h.const_mul 4
  have hSqrt : Tendsto (fun n ↦ Real.sqrt (Real.exp (4*((k n+1:ℕ):ℝ)*(a n)^2)-1)) atTop (𝓝 0) := by
    have hC : Continuous (fun x : ℝ ↦ Real.sqrt (Real.exp x-1)) :=
      Real.continuous_sqrt.comp (Real.continuous_exp.sub continuous_const)
    have h := (hC.tendsto 0).comp hExpArg
    simpa only [Function.comp_def,Real.exp_zero,sub_self,Real.sqrt_zero] using h
  have hBound : Tendsto (fun n ↦ 4*e n+2*Real.sqrt (Real.exp (4*((k n+1:ℕ):ℝ)*(a n)^2)-1))
      atTop (𝓝 0) := by
    have h : Tendsto e atTop (𝓝 0) := hTail
    simpa only [mul_zero,add_zero] using (h.const_mul 4).add (hSqrt.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hBound
  have hR' : Tendsto r atTop (𝓝 0) := hR
  filter_upwards [hR'.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)), hu, hGap, hBulk] with n hn hun hgap hb
  have hr : 0 ≤ r n := by unfold r gibbsIncrementRadius; positivity [hW n, hL n, hun]
  have hEq : δ*r n = 1000*(2*L n/W n+Real.sqrt (28*u n/W n)) := by
    unfold r gibbsIncrementRadius
    field_simp
  have hSmall : 2*(2*L n/W n+Real.sqrt (28*u n/W n)) ≤ 1/4 := by
    have h := mul_le_mul hδ' hn.le hr zero_le_one
    nlinarith only [h,hEq]
  exact hTV (hq n) hδ hδ' hb (hW n) (hL n) hgap hun hSmall
    (k n) (hk n) (hH n) (hLip n) (hFin n) (by linarith only [hn])

theorem tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_varyingLogSlope
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n)
    (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L n * ∑ i, |y.val i-z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight q (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ) * (L n + Real.log (W n)) ^ 2 / W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n) : Measure (RingIncrements (k n+1)))
      (quadraticRingGaussianIncrementLaw q (W n) (k n) : Measure (RingIncrements (k n+1)))) atTop (𝓝 0) :=
  tendsto_tvDist_pinnedRingGibbsProbabilityLaw_of_varyingEnergyAndSlope (fun _ ↦ q)
    (fun _ ↦ hq) hδ hδ' (Eventually.of_forall fun _ ↦ hBulk) k hk W L hW hL hWidth H hH hLip hFin hScale

end NHBandPoisson
