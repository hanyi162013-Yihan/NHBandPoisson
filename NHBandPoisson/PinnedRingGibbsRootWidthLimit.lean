module

public import NHBandPoisson.GibbsScoreCubeRootWidthRates
public import NHBandPoisson.PinnedRingGibbsMomentComparison
public import NHBandPoisson.PinnedRingGibbsLogWidthLimit

/-! The nonlinear Gibbs reference has the Brownian bridge limit
when the ring length is little-o of the square root of width. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 6400000 in
theorem tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_rootWidth {q δ L : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1)
    (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hgap : ∀ n, L < W n/2)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L*∑ i, |y.val i-z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight q (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/Real.sqrt (W n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n) : Measure (RingIncrements (k n+1)))
      (quadraticRingGaussianIncrementLaw q (W n) (k n) : Measure (RingIncrements (k n+1)))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hTV⟩ := exists_tvDist_pinnedRingGibbsProbabilityLaw_le_of_moments hδ hδ' hL
  obtain ⟨hu,hR,hMoment,hTail⟩ :=
    scoreCubeMomentRates_of_rootWidth hδ hL (fun n ↦ k n+1) W hW hWidth hScale
  let u (n : ℕ) := 2*Real.log (W n)
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) L (u n)
  let α (n : ℕ) := ((k n+1:ℕ):ℝ)/Real.sqrt (W n)
  let d (n : ℕ) := Real.sqrt (α n)
  let T (n : ℕ) := 2*((k n+1:ℕ):ℝ)*Real.exp (-(u n))
  let e (n : ℕ) := T n+C*α n/d n
  have hW₁ (n : ℕ) : 1 ≤ W n := (Real.one_le_exp (by norm_num)).trans (hW n)
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW₁ n)
  have hα (n : ℕ) : 0 < α n := by unfold α; positivity [hWp n]
  have hd (n : ℕ) : 0 < d n := Real.sqrt_pos.mpr (hα n)
  have hr (n : ℕ) : 0 ≤ r n := by unfold r gibbsIncrementRadius; positivity [hWp n,hu n]
  have hD : Tendsto d atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hScale
  have hE : Tendsto e atTop (𝓝 0) := by
    have h := (show Tendsto T atTop (𝓝 0) from hTail).add (hD.const_mul C)
    rw [mul_zero,add_zero] at h
    refine h.congr fun n ↦ ?_
    have hSq : (d n)^2 = α n := Real.sq_sqrt (hα n).le
    unfold e
    rw [← hSq]
    field_simp [(hd n).ne']
  have hBound : Tendsto (fun n ↦ 2*(Real.exp (2*d n)/(1-e n)-1)+4*e n) atTop (𝓝 0) := by
    have hTwo : Tendsto (fun n ↦ 2*d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hD.const_mul 2
    have hExp : Tendsto (fun n ↦ Real.exp (2*d n)) atTop (𝓝 1) := by
      simpa only [Real.exp_zero,Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hTwo
    have hDen : Tendsto (fun n ↦ 1-e n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=1)).sub hE
    have h := (((hExp.div hDen one_ne_zero).sub_const 1).const_mul 2).add (hE.const_mul 4)
    simpa only [Pi.div_apply,div_one,sub_self,mul_zero,zero_add] using h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hBound
  filter_upwards [hR.eventually (Iio_mem_nhds zero_lt_one),hMoment.eventually (Iio_mem_nhds zero_lt_one),
    hE.eventually (Iio_mem_nhds zero_lt_one)] with n hR₁ hM he
  have hEq : δ*r n = 1000*(2*L/W n+Real.sqrt (28*u n/W n)) := by
    unfold r gibbsIncrementRadius
    field_simp
  have hSmall : 2*(2*L/W n+Real.sqrt (28*u n/W n)) ≤ 1/4 := by
    have h := mul_le_mul hδ' hR₁.le (hr n) zero_le_one
    nlinarith only [h,hEq]
  exact hTV hq hBulk (hW₁ n) (hgap n) (hu n) (hd n) hSmall
    (k n) (hk n) (hH n) (hLip n) (hFin n) hR₁.le hM.le he

theorem tendsto_pinnedRingGibbsInterpolatedPathLaw_of_rootWidth {q δ L : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hL : 0 ≤ L)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, Real.exp 1 ≤ W n) (hWidth : Tendsto W atTop atTop)
    (hgap : ∀ n, L < W n/2)
    (H : ∀ n, RingIncrements (k n+1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y-H n z ≤ L*∑ i, |y.val i-z.val i|)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/Real.sqrt (W n)) atTop (𝓝 0)) :
    let hq' : q < 1 := by linarith
    let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) hq hq'.le
      ((Real.exp_pos 1).le.trans (hW n)) (hgap n) (hH n) (hLip n)
    Tendsto (fun n ↦ (pinnedRingGibbsProbabilityLaw (k n) q (W n) (H n) (hFin n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt (W n/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw q hq hq')) := by
  intro hq' hFin
  have hTV := tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_rootWidth
    hq hδ hδ' hBulk hL k hk W hW hWidth hgap H hH hLip hFin hScale
  exact tendsto_ringIncrementPathReadout_of_totalVariation hq hq' k hK W
    (fun n ↦ (Real.exp_pos 1).trans_le (hW n)) _ hTV

theorem tendsto_positiveRingReferenceInterpolatedPathLaw_of_rootWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/Real.sqrt (W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (ringIncrementPathReadout (k n+1) (Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw (‖z‖ ^ 2) (sq_nonneg ‖z‖) hBulk)) := by
  have hW₁ (n : ℕ) : (31:ℝ) ≤ W n := by exact_mod_cast hW n
  exact tendsto_pinnedRingGibbsInterpolatedPathLaw_of_rootWidth
    (sq_nonneg ‖z‖) (show 0 < 1-‖z‖ ^ 2 by linarith) (by nlinarith [sq_nonneg ‖z‖])
    (by ring_nf; exact le_rfl) (by norm_num : (0:ℝ) ≤ 15) k hk hK
    (fun n ↦ (W n:ℝ)) (fun n ↦ Real.exp_one_lt_three.le.trans (by linarith [hW₁ n])) hWidth
    (fun n ↦ by linarith [hW₁ n])
    (fun n y ↦ Real.log (positiveRingReference (a n) z y))
    (fun n ↦ (continuous_log_positiveRingReference (a n) z).measurable)
    (fun n ↦ log_positiveRingReference_sub_le (a n) z) hScale

end NHBandPoisson
