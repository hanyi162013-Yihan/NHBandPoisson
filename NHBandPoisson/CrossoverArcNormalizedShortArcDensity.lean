module

public import NHBandPoisson.CrossoverArcPhysicalShortArcDensity

/-! Absolute normalization of the marked short-arc density from the
unmarked intensity at the origin. -/

@[expose] public noncomputable section

open Filter
open scoped Topology NNReal ENNReal

namespace NHBandPoisson

theorem tendsto_crossoverArcIntervalCenterDensity_shortArc_of_centerIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (hCenter : Tendsto (fun n ↦ crossoverRankOneSpectralDensity (l n) (k n) 0 /
      (crossoverRankOneRingSize (l n) (k n):ℝ)) atTop (𝓝 Real.pi⁻¹))
    (w : ℂ) (d : unitInterval) (a : ∀ n, Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    Tendsto (fun n ↦ (crossoverArcIntervalCenterDensity (k n) w d (a n)).toReal) atTop
      (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2) / Real.pi)) := by
  intro S
  obtain ⟨c,_,hMass,H⟩ := exists_tendsto_crossoverArcIntervalCenterDensity_shortArc_withIntensity
    hτ l k hl hk hLen hRatio
  have hOne : Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 1) := by
    simpa only [crossoverArcCenterIntensityRatio,mul_inv_cancel₀ Real.pi_ne_zero] using hCenter.const_mul Real.pi
  have hc : c=1 := tendsto_nhds_unique hMass hOne
  have h := H w d a hB ha
  change Tendsto _ atTop (𝓝 ((c/Real.pi)*crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2))) at h
  rwa [hc,one_div,inv_mul_eq_div] at h

end NHBandPoisson
