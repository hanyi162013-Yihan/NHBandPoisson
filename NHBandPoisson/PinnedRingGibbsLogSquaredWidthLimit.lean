module

public import NHBandPoisson.GibbsScoreCubeLogSquaredWidthRates
public import NHBandPoisson.PinnedRingGibbsClippedComparison
public import NHBandPoisson.PinnedRingGibbsLogWidthLimit

/-! The centered exponential moment of the clipped tilt yields the
nonlinear ring bridge limit at the length scale W/(log W)^2. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5900000 in
theorem tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_logSquaredWidth
    {q δ L : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hgap : ∀ n, L < W n/2)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L*∑ i, |y.val i-z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight q (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.log (W n))^2/W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n) : Measure (RingIncrements (k n+1)))
      (quadraticRingGaussianIncrementLaw q (W n) (k n) : Measure (RingIncrements (k n+1)))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hTV⟩ := exists_tvDist_pinnedRingGibbsProbabilityLaw_le_of_clipping
  obtain ⟨hu,hR,hMoment,hTail⟩ :=
    scoreCubeClippedRates_of_logSquaredWidth hδ hL hC.le (fun n ↦ k n+1) W hW hWidth hScale
  let u (n : ℕ) := 2*Real.log (W n)
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) L (u n)
  let a (n : ℕ) := 24*(W n*C*(2*r n)^2+L)/(δ*Real.sqrt (W n))
  let e (n : ℕ) := 2*((k n+1:ℕ):ℝ)*Real.exp (-(u n))
  have hWp (n : ℕ) : 0 < W n := (Real.exp_pos 1).trans_le (hW n)
  have hr (n : ℕ) : 0 ≤ r n := by unfold r gibbsIncrementRadius; positivity [hWp n,hu n]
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
  filter_upwards [hR'.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  have hEq : δ*r n = 1000*(2*L/W n+Real.sqrt (28*u n/W n)) := by
    unfold r gibbsIncrementRadius
    field_simp
  have hSmall : 2*(2*L/W n+Real.sqrt (28*u n/W n)) ≤ 1/4 := by
    have h := mul_le_mul hδ' hn.le (hr n) zero_le_one
    nlinarith only [h,hEq]
  exact hTV hq hδ hδ' hBulk (hWp n) hL (hgap n) (hu n) hSmall
    (k n) (hk n) (hH n) (hLip n) (hFin n) (by linarith only [hn])

theorem tendsto_positiveRingReferenceInterpolatedPathLaw_of_logSquaredWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.log (W n:ℝ))^2/(W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw (‖z‖ ^ 2) (sq_nonneg ‖z‖) hBulk)) := by
  let q := ‖z‖ ^ 2
  let δ := 1-q
  let H (n : ℕ) (y : RingIncrements (k n+1)) := Real.log (positiveRingReference (a n) z y)
  have hq : 0 ≤ q := sq_nonneg _
  have hδ : 0 < δ := sub_pos.mpr hBulk
  have hδ' : δ ≤ 1 := sub_le_self _ hq
  have hBulk' : q ≤ 1-δ := by unfold δ; linarith
  have hW₁ (n : ℕ) : (31:ℝ) ≤ W n := by exact_mod_cast hW n
  have hWp (n : ℕ) : 0 < (W n:ℝ) := by linarith [hW₁ n]
  have hExp (n : ℕ) : Real.exp 1 ≤ W n := Real.exp_one_lt_three.le.trans (by linarith [hW₁ n])
  have hGap (n : ℕ) : (15:ℝ) < (W n:ℝ)/2 := by linarith [hW₁ n]
  have hH (n : ℕ) : Measurable (H n) := (continuous_log_positiveRingReference (a n) z).measurable
  have hLip (n : ℕ) := log_positiveRingReference_sub_le (n:=k n) (a n) z
  let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) hq hBulk.le (hWp n).le (hGap n) (hH n) (hLip n)
  have hTV := tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_logSquaredWidth
    hq hδ hδ' hBulk' (by norm_num : (0:ℝ) ≤ 15)
    k hk (fun n ↦ (W n:ℝ)) hExp hWidth hGap H hH hLip hFin hScale
  exact tendsto_ringIncrementPathReadout_of_totalVariation hq hBulk k hK (fun n ↦ (W n:ℝ)) hWp _ hTV

end NHBandPoisson
