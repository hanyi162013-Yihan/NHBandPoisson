module

public import CrossoverArcCalibratedWindowPair
public import NHBandPoisson.CrossoverArcZeroMarkCompanion

/-! The zero-mark Schur density identifies the actual spatial root
intensity on bounded windows and discharges the mass hypothesis in
the short-arc factorial moment estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

theorem crossoverArcIntervalWindowCompanionMoment_zero_eq_density {l : ℕ}
    (k : ℕ) (d : unitInterval) (a : Fin (l+1)→ℂ) {D : Set ℂ} (hD : MeasurableSet D) :
    crossoverArcIntervalWindowCompanionMoment k 0 d a D=
      ∫⁻ z in D,crossoverArcIntervalPinDensity k z 0 d a := by
  let m := l+(l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  let A := crossoverArcDiscreteInterval l d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale l k
  let b := crossoverArcIntervalPinGauge d a
  let ψ := D.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
  have hψ (z : ℂ) : ψ z≠⊤ := by
    by_cases hz : z∈D <;> simp [ψ,hz]
  unfold crossoverArcIntervalWindowCompanionMoment
  dsimp only
  rw [lintegral_crossoverRingArcGaugedCompanion_zero_eq_density h (Nat.add_comm 1 m)
    A a hε b (measurable_crossoverArcIntervalPinGauge d a) ψ
    (measurable_const.indicator hD) hψ,← lintegral_indicator hD]
  apply lintegral_congr
  intro z
  change ψ z*crossoverArcIntervalPinDensity k z 0 d a=
    D.indicator (fun z ↦ crossoverArcIntervalPinDensity k z 0 d a) z
  by_cases hz : z∈D <;> simp [ψ,hz]

private theorem eventually_crossoverArcIntervalCenterDensity_zero_mem_uniform_profiles
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) {B : ℝ} (hB : 0≤B) {U : Set ℝ≥0∞}
    (hU : U∈𝓝 (ENNReal.ofReal ((d:ℝ)/Real.pi))) :
    ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
      crossoverArcIntervalCenterDensity (k n) 0 d a∈U := by
  classical
  let bad (n : ℕ) (a : Fin (l n+1)→ℂ) :=
    (∀ i,‖a i‖≤B) ∧ crossoverArcIntervalCenterDensity (k n) 0 d a∉U
  let a (n : ℕ) : Fin (l n+1)→ℂ := if h : ∃ v,bad n v then h.choose else 0
  have ha (n : ℕ) (i : Fin (l n+1)) : ‖a n i‖≤B := by
    unfold a
    split
    next h => exact h.choose_spec.1 i
    next => simpa using hB
  have hReal := tendsto_crossoverArcIntervalCenterDensity_zeroMark hτ l k hl hk hLen hRatio d a hB ha
  have h : Tendsto (fun n ↦ crossoverArcIntervalCenterDensity (k n) 0 d (a n)) atTop
      (𝓝 (ENNReal.ofReal ((d:ℝ)/Real.pi))) := by
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal).congr'
    filter_upwards [eventually_pi_mul_crossoverArcIntervalCenterDensity_eq_signed
      hτ l k hk hLen hRatio 0 d a hB ha] with n hn
    exact ENNReal.ofReal_toReal hn.1
  filter_upwards [h.eventually hU] with n hn
  intro v hv
  by_contra! hFail
  have hex : ∃ v,bad n v := ⟨v,hv,hFail⟩
  have hBad : bad n (a n) := by simpa only [a,dite_eq_left hex] using hex.choose_spec
  exact hBad.2 hn

theorem tendsto_lintegral_crossoverArcIntervalPinDensity_zero_weighted
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B)
    (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : Bornology.IsBounded D) (ν : Measure ℂ)
    (hν : ∀ᵐ z ∂ν,z∈D) (hV : ν univ≠⊤) :
    Tendsto (fun n ↦ ∫⁻ z,crossoverArcIntervalPinDensity (k n) z 0 d (a n) ∂ν) atTop
      (𝓝 (ENNReal.ofReal ((d:ℝ)/Real.pi)*ν univ)) := by
  let c := (d:ℝ)/Real.pi
  let V := ν univ
  obtain ⟨R,hRad⟩ := hD.exists_norm_le
  let R₀ := max R 0
  have hR₀ : 0≤R₀ := le_max_right _ _
  have hc : 0≤c := div_nonneg d.property.1 Real.pi_pos.le
  have hBounds (η : ℝ) (hη : 0<η) :
      ∀ᶠ n in atTop, ENNReal.ofReal (c-η)*V≤(∫⁻ z,crossoverArcIntervalPinDensity (k n) z 0 d (a n) ∂ν) ∧
        (∫⁻ z,crossoverArcIntervalPinDensity (k n) z 0 d (a n) ∂ν)≤ENNReal.ofReal (c+η)*V := by
    have hU : Icc (ENNReal.ofReal (c-η)) (ENNReal.ofReal (c+η))∈𝓝 (ENNReal.ofReal c) := by
      have hUpper : ENNReal.ofReal c<ENNReal.ofReal (c+η) :=
        (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hc hη)).2 (lt_add_of_pos_right _ hη)
      by_cases h : c-η≤0
      · rw [ENNReal.ofReal_eq_zero.mpr h]
        exact Filter.mem_of_superset (Iio_mem_nhds hUpper) fun _ hx ↦ ⟨zero_le,hx.le⟩
      · have hc' : 0<c := (lt_of_not_ge h).trans (sub_lt_self _ hη)
        exact Icc_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff hc').2 (sub_lt_self _ hη)) hUpper
    filter_upwards [eventually_crossoverArcIntervalCenterDensity_zero_mem_uniform_profiles
      hτ l k hl hk hLen hRatio d (add_nonneg hB hR₀) hU] with n hn
    have hPoint (z : ℂ) (hz : z∈D) :
        crossoverArcIntervalPinDensity (k n) z 0 d (a n)∈
          Icc (ENNReal.ofReal (c-η)) (ENNReal.ofReal (c+η)) := by
      rw [crossoverArcIntervalPinDensity_eq_centerDensity]
      apply hn
      intro i
      exact (norm_crossoverArcIntervalPinProfile_le d (a n) z i).trans
        (add_le_add (ha n i) ((hRad z hz).trans (le_max_left _ _)))
    constructor
    · rw [← show (∫⁻ _z,ENNReal.ofReal (c-η) ∂ν)=ENNReal.ofReal (c-η)*V by
        rw [lintegral_const]]
      apply lintegral_mono_ae
      filter_upwards [hν] with z hz using (hPoint z hz).1
    · rw [← show (∫⁻ _z,ENNReal.ofReal (c+η) ∂ν)=ENNReal.ofReal (c+η)*V by
        rw [lintegral_const]]
      apply lintegral_mono_ae
      filter_upwards [hν] with z hz using (hPoint z hz).2
  have hId : Tendsto (fun e : ℝ ↦ e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hConst : Tendsto (fun _ : ℝ ↦ c) (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds
  have hM {f : ℝ→ℝ} (hf : Tendsto f (𝓝[>]0) (𝓝 c)) :
      Tendsto (fun e ↦ ENNReal.ofReal (f e)*V) (𝓝[>]0) (𝓝 (ENNReal.ofReal c*V)) :=
    ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf) (Or.inr hV)
  have hL := hM (show Tendsto (fun e ↦ c-e) (𝓝[>]0) (𝓝 c) by
    simpa only [sub_zero] using hConst.sub hId)
  have hU := hM (show Tendsto (fun e ↦ c+e) (𝓝[>]0) (𝓝 c) by
    simpa only [add_zero] using hConst.add hId)
  rw [tendsto_order]
  have hPos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
  constructor
  · intro b hb
    obtain ⟨η,hη,hLt⟩ := (hPos.and (hL.eventually (Ioi_mem_nhds hb))).exists
    exact (hBounds η hη).mono fun _ hn ↦ hLt.trans_le hn.1
  · intro b hb
    obtain ⟨η,hη,hLt⟩ := (hPos.and (hU.eventually (Iio_mem_nhds hb))).exists
    exact (hBounds η hη).mono fun _ hn ↦ hn.2.trans_lt hLt

theorem tendsto_crossoverArcIntervalWindowCompanionMoment_zero
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B)
    (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : IsCompact D) :
    Tendsto (fun n ↦ crossoverArcIntervalWindowCompanionMoment (k n) 0 d (a n) D) atTop
      (𝓝 (ENNReal.ofReal ((d:ℝ)*(volume D).toReal/Real.pi))) := by
  have hV := hD.measure_lt_top (μ:=volume)
  have h := tendsto_lintegral_crossoverArcIntervalPinDensity_zero_weighted hτ l k hl hk hLen hRatio
    d a hB ha hD.isBounded ((volume : Measure ℂ).restrict D) (ae_restrict_mem hD.measurableSet)
    (by rw [Measure.restrict_apply_univ]; exact hV.ne)
  have hLim : ENNReal.ofReal ((d:ℝ)/Real.pi)*volume D=
      ENNReal.ofReal ((d:ℝ)*(volume D).toReal/Real.pi) := by
    calc
      _ = ENNReal.ofReal (((d:ℝ)/Real.pi)*(volume D).toReal) := by
        rw [ENNReal.ofReal_mul (div_nonneg d.property.1 Real.pi_pos.le),ENNReal.ofReal_toReal hV.ne]
      _ = _ := congrArg ENNReal.ofReal (by ring)
  rw [Measure.restrict_apply_univ,hLim] at h
  exact h.congr (fun n ↦ (crossoverArcIntervalWindowCompanionMoment_zero_eq_density
    (k n) d (a n) hD.measurableSet).symm)

theorem tendsto_lintegral_crossoverArcIntervalWindowCount
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B)
    (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : IsCompact D) :
    Tendsto (fun n ↦ ∫⁻ X : BandMatrix (1+k n) (l n+1),
      (crossoverArcWindowEquationCount (crossoverArcDiscreteInterval (l n) d) X (a n)
        (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) D:ℝ≥0∞)
        ∂matrixLaw (1+k n) (l n+1)) atTop
      (𝓝 (ENNReal.ofReal ((d:ℝ)*(volume D).toReal/Real.pi))) := by
  simpa only [crossoverArcIntervalWindowCompanionMoment_zero_eq_count _ _ _ hD.measurableSet] using
    tendsto_crossoverArcIntervalWindowCompanionMoment_zero hτ l k hl hk hLen hRatio d a hB ha hD

theorem eventually_crossoverArcIntervalWindowFactorial_le_shortArc_unconditional
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ}
    (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : IsCompact D)
    (hVol : 0<(volume D).toReal) {δ : ℝ} (hδ : 0<δ) (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ) :
    ∀ η>0,∀ᶠ n in atTop,
      let N (X : BandMatrix (1+k n) (l n+1)) := crossoverArcWindowEquationCount
        (crossoverArcDiscreteInterval (l n) d) X (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) D
      (∫⁻ X,((N X*(N X-1):ℕ):ℝ≥0∞) ∂matrixLaw (1+k n) (l n+1)) ≤
        ENNReal.ofReal ((2*(volume D).toReal*δ^2/(Real.pi*Real.log 2))*d*(d+(3*τ/2)*d^2/6)+η) :=
  eventually_crossoverArcIntervalWindowFactorial_le_shortArc hτ l k hl hk hLen hRatio
    d hd a hB ha hD hVol hδ hDiam
    (tendsto_crossoverArcIntervalWindowCompanionMoment_zero hτ l k hl hk hLen hRatio d a hB ha hD)

end NHBandPoisson
