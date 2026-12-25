module

public import NHBandPoisson.CrossoverCenterRetainedPrefactor

/-! The retained heat coefficient has a positive finite limit by
comparison of the centered coarea and heat prefactors. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem exists_tendsto_crossoverCenterRetainedOrdinaryCoefficient_pos
    (k : ℕ) (l W : ℕ→ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto W atTop atTop) {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    ∃ c>0,Tendsto (fun n ↦ (crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal)
      atTop (𝓝 c) := by
  let d := k+1
  let N n := W n*(l n+1)
  let p n := W n-d
  let s n := (l n+1:ℝ)*(3/(2*(W n:ℝ)))
  let T := crossoverBrownianTime τ
  have hT : 0<T := by unfold T crossoverBrownianTime; positivity
  have hs : Tendsto s atTop (𝓝 T) := by
    have h := hRatio.const_mul (3/2:ℝ)
    have hT' : (3/2:ℝ)*τ=T := by unfold T crossoverBrownianTime; ring
    rw [hT'] at h
    refine h.congr fun n ↦ ?_
    unfold s
    ring
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hWidth
  let c := Real.exp (τ*crossoverPositivePressure k 0)
  have hP₀ := tendsto_ginibreFrameTrueTangentMeasure_univ_eq_pressure k (fun _ ↦ 0)
    (q₀:=0) (δ:=1) le_rfl (by norm_num) zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds l W hL hW hWide hτ hRatio
  have hP : Tendsto (fun n ↦ (ginibreFrameTrueTangentMeasure k (l n) (W n) 0 univ).toReal)
      atTop (𝓝 c) := by
    simpa only [Function.comp_def,c,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hP₀
  let z n := (crossoverSpatialCenteredDividedPrefactor k (l n) (p n) / ginibreMicroscopicDividedScale d (N n)) *
    (crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal
  have hz : Tendsto z atTop (𝓝 (c*crossoverCompactTangentReturnFactor d T)) := by
    refine (hP.mul (tendsto_crossoverCompactTangentReturnFactor d hT s hs)).congr' ?_
    filter_upwards [hWidth.eventually_ge_atTop (k+2)] with n hn
    have hp : 0<p n := by unfold p d; omega
    have hWidth' : (k+1)+p n=W n := Nat.add_sub_of_le (by omega)
    have h := crossoverSpatialCenteredDividedPrefactor_mul_centerRetainedOrdinaryCoefficient k (l n) (p n) hp
    dsimp only at h
    rw [hWidth'] at h
    exact h.symm
  have hp : Tendsto p atTop atTop := tendsto_atTop.mpr fun m ↦ by
    filter_upwards [hWidth.eventually_ge_atTop (m+(k+1))] with n hn
    unfold p d
    omega
  have hW' : ∀ᶠ n in atTop,(k+1)+p n=W n :=
    (hWidth.eventually_ge_atTop (k+1)).mono fun n hn ↦ Nat.add_sub_of_le hn
  have hRatio' : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 τ) := by
    apply hRatio.congr'
    filter_upwards [hW'] with n hn
    rw [hn]
  obtain ⟨b,hb,hB⟩ := exists_tendsto_crossoverSpatialCenteredDividedPrefactor_div_scale k l p hτ hL hp hRatio'
  let B := Real.exp (τ*(((k+1:ℕ):ℝ)^3)/2)*b
  have hB₀ : 0<B := mul_pos (Real.exp_pos _) hb
  let f n := crossoverSpatialCenteredDividedPrefactor k (l n) (p n) / ginibreMicroscopicDividedScale d (N n)
  have hF : Tendsto f atTop (𝓝 B) := by
    apply hB.congr'
    filter_upwards [hW'] with n hn
    unfold f N d
    rw [hn]
  have hPos : 0<crossoverCompactTangentReturnFactor d T := by
    rw [crossoverCompactTangentReturnFactor_eq_heatRatio d hT]
    exact div_pos (ginibreUnitarySpectralHeatPeak_pos d T hT) (ginibreHeatGaussianPrefactor_pos d T hT)
  refine ⟨c*crossoverCompactTangentReturnFactor d T/B,
    div_pos (mul_pos (Real.exp_pos _) hPos) hB₀,?_⟩
  apply (hz.div hF hB₀.ne').congr'
  filter_upwards [hF.eventually_const_lt hB₀] with n hn
  unfold z f
  exact mul_div_cancel_left₀ _ hn.ne'

end NHBandPoisson
