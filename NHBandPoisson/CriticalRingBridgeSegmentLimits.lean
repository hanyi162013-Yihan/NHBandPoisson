module

public import NHBandPoisson.CriticalRingBridgeSegmentRefresh

/-! Shrinking the cut to zero makes the refreshed full bridge converge
uniformly to the old one, while its rescaled initial segment converges
uniformly to an independent Brownian motion. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem continuous_criticalRingBridgeLocalScale : Continuous criticalRingBridgeLocalScale :=
  Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_subtype_val))

theorem tendsto_criticalRingBridgeInitialPart_zero (h : ℕ → unitInterval)
    (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1)
    (hT : Tendsto h atTop (𝓝 0)) (f : C(unitInterval, ℝ)) (hf : f 0 = 0) :
    Tendsto (fun n ↦ criticalRingBridgeInitialPart (h n) f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hC⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε/2) (by positivity)
  have hSmall := Metric.tendsto_nhds.mp hT δ hδ
  filter_upwards [hSmall] with n hn
  rw [dist_zero_right]
  suffices hB : ‖criticalRingBridgeInitialPart (h n) f‖ ≤ ε/2 by linarith only [hB,hε]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hT' (u : unitInterval) (hu : u ≤ h n) : ‖f u‖ ≤ ε/2 := by
    have hD : dist u 0 ≤ dist (h n) 0 := by
      change |(u:ℝ)-0| ≤ |(h n:ℝ)-0|
      simpa only [sub_zero,abs_of_nonneg u.2.1,abs_of_nonneg (h n).2.1] using (show (u:ℝ) ≤ (h n:ℝ) from hu)
    have hNear := hC (hD.trans_lt hn)
    simpa only [hf,dist_zero_right] using hNear.le
  rcases le_total t (h n) with ht | ht
  · rw [criticalRingBridgeInitialPart_left (h₀ n) (h₁ n) f t ht]
    exact hT' t ht
  · rw [criticalRingBridgeInitialPart_right (h n) f t ht,norm_mul]
    have hG : ‖criticalRingBridgeRegressionDirection (h n) t‖ ≤ 1 :=
      ((criticalRingBridgeRegressionDirection (h n)).norm_coe_le_norm t).trans
        (norm_criticalRingBridgeRegressionDirection_le_one _)
    exact (mul_le_of_le_one_right (norm_nonneg _) hG).trans (hT' (h n) le_rfl)

theorem tendsto_criticalRingBridgeFreshInitialPart_zero (h : ℕ → unitInterval)
    (hT : Tendsto h atTop (𝓝 0)) (p : C(unitInterval, ℝ) × ℝ) :
    Tendsto (fun n ↦ criticalRingBridgeFreshInitialPart (h n) p) atTop (𝓝 0) := by
  have hR : Tendsto (fun n ↦ (h n:ℝ)) atTop (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto.comp hT
  have hS : Tendsto (fun n ↦ Real.sqrt (h n:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hR.sqrt
  have hZ : Tendsto (fun n ↦ criticalRingBridgeCutHeight (h n) p.2) atTop (𝓝 0) := by
    simpa only [criticalRingBridgeCutHeight,zero_mul,Function.comp_apply] using
      ((hS.mul (continuous_criticalRingBridgeLocalScale.continuousAt.tendsto.comp hT)).mul_const p.2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ Real.sqrt (h n:ℝ)*‖p.1‖+‖criticalRingBridgeCutHeight (h n) p.2‖)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · change ‖Real.sqrt (h n:ℝ) • p.1.comp (unitIntervalCappedQuotientTime (h n))+
      criticalRingBridgeCutHeight (h n) p.2 • criticalRingBridgeRegressionDirection (h n)‖ ≤
      Real.sqrt (h n:ℝ)*‖p.1‖+‖criticalRingBridgeCutHeight (h n) p.2‖
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply add_le_add
    · refine mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ p.1.norm_coe_le_norm _) (Real.sqrt_nonneg _)
    · exact mul_le_of_le_one_right (norm_nonneg _) (norm_criticalRingBridgeRegressionDirection_le_one _)
  · simpa only [zero_mul,norm_zero,zero_add] using (hS.mul_const ‖p.1‖).add hZ.norm

theorem tendsto_criticalRingBridgeSegmentRefresh (h : ℕ → unitInterval)
    (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1) (hT : Tendsto h atTop (𝓝 0))
    (p : C(unitInterval, ℝ) × (C(unitInterval, ℝ) × ℝ)) (hp : p.1 0 = 0) :
    Tendsto (fun n ↦ criticalRingBridgeSegmentRefresh (h n) p) atTop (𝓝 p.1) := by
  have hI := tendsto_criticalRingBridgeInitialPart_zero h h₀ h₁ hT p.1 hp
  have hB := tendsto_criticalRingBridgeFreshInitialPart_zero h hT p.2
  have hL := ((tendsto_const_nhds (x := p.1)).sub hI).add hB
  rw [sub_zero,add_zero] at hL
  refine hL.congr fun n ↦ ?_
  change p.1-(p.1-criticalRingBridgeRetained (h n) p.1)+criticalRingBridgeFreshInitialPart (h n) p.2 =
    criticalRingBridgeRetained (h n) p.1+criticalRingBridgeFreshInitialPart (h n) p.2
  rw [sub_sub_cancel]

def criticalRingBridgeLocalMotion (h : unitInterval) (p : C(unitInterval, ℝ) × ℝ) : C(unitInterval, ℝ) :=
  p.1+(criticalRingBridgeLocalScale h*p.2) • unitIntervalTime

theorem continuous_criticalRingBridgeLocalMotion (h : unitInterval) :
    Continuous (criticalRingBridgeLocalMotion h) :=
  continuous_fst.add ((continuous_snd.const_mul _).smul continuous_const)

theorem tendsto_criticalRingBridgeLocalMotion (h : ℕ → unitInterval)
    (hT : Tendsto h atTop (𝓝 0)) (p : C(unitInterval, ℝ) × ℝ) :
    Tendsto (fun n ↦ criticalRingBridgeLocalMotion (h n) p) atTop (𝓝 (criticalRingBridgeLocalMotion 0 p)) :=
  tendsto_const_nhds.add
    (((continuous_criticalRingBridgeLocalScale.continuousAt.tendsto.comp hT).mul_const p.2).smul_const _)

theorem criticalRingBridgeSegmentRefresh_comp_scaled {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) (p : C(unitInterval, ℝ) × (C(unitInterval, ℝ) × ℝ)) :
    (criticalRingBridgeSegmentRefresh h p).comp (unitIntervalScaledTime h) =
      Real.sqrt (h:ℝ) • criticalRingBridgeLocalMotion h p.2 := by
  ext t
  rw [ContinuousMap.comp_apply,criticalRingBridgeSegmentRefresh_scaled_eval h₀ h₁ t]
  change Real.sqrt (h:ℝ)*(p.2.1 t+(t:ℝ)*(criticalRingBridgeLocalScale h*p.2.2)) =
    Real.sqrt (h:ℝ)*(p.2.1 t+(criticalRingBridgeLocalScale h*p.2.2)*(t:ℝ))
  rw [mul_comm (t:ℝ)]

end NHBandPoisson
