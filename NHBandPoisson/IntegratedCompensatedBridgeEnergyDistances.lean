module

public import NHBandPoisson.IntegratedCompensatedBridgeEnergyProfiles
public import NHBandPoisson.CompensatedBridgeEnergyTailCrossings

/-! Integrating the absolute tail differences gives positive leading
constants, the corresponding L¹ density derivative norms. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem abs_integral_abs_sub_le_integral_abs_sub
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ x, |f x| ∂μ)-(∫ x, |g x| ∂μ)| ≤ ∫ x, |f x-g x| ∂μ := by
  rw [← integral_sub hf.abs hg.abs]
  exact abs_integral_le_integral_abs.trans <|
    integral_mono (hf.abs.sub hg.abs).abs (hf.sub hg).abs fun x ↦ by
      apply abs_le.mpr
      refine ⟨?_,abs_sub_abs_le_abs_sub _ _⟩
      have h := abs_sub_abs_le_abs_sub (g x) (f x)
      rw [abs_sub_comm (g x) (f x)] at h
      linarith

theorem tendsto_integral_abs_of_tendsto_integral_abs_sub {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ᶠ N in atTop, Integrable (F N)) (hG : Integrable G)
    (h : Tendsto (fun N ↦ ∫ x, |F N x-G x|) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ x, |F N x|) atTop (𝓝 (∫ x, |G x|)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [hF] with N hInt
  rw [Real.dist_eq]
  exact abs_integral_abs_sub_le_integral_abs_sub hInt hG

theorem tendsto_scaled_integral_abs_of_integrated_profile
    (p : ℕ) {F : ℕ → ℝ → ℝ} {P : ℝ → ℝ} {b c : ℝ}
    (hF : ∀ᶠ N in atTop, Integrable (F N)) (hP : Integrable P) (hc : 0 < c)
    (h : Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^p*F N x-b*P (x/c)|) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^p*(∫ x, |F N x|)) atTop
      (𝓝 (c*|b| *(∫ u, |P u|))) := by
  let G (x : ℝ) := b*P (x/c)
  have hG : Integrable G := by
    simpa only [G,div_eq_inv_mul] using
      (hP.comp_mul_left' (inv_ne_zero hc.ne')).const_mul b
  have hT := tendsto_integral_abs_of_tendsto_integral_abs_sub
    (F:=fun N x ↦ (N:ℝ)^p*F N x) (G:=G)
    (hF.mono fun N hn ↦ hn.const_mul _) hG h
  have hEq (N : ℕ) : (∫ x, |(N:ℝ)^p*F N x|) = (N:ℝ)^p*(∫ x, |F N x|) := by
    simp_rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^p),integral_const_mul]
  have hEG : (∫ x, |G x|) = c*|b| *(∫ x, |P x|) := by
    simp_rw [G,abs_mul,integral_const_mul]
    rw [Measure.integral_comp_div (fun u ↦ |P u|) c,abs_of_pos hc,smul_eq_mul]
    ring
  simp_rw [hEq,hEG] at hT
  exact hT

namespace PlanarPoissonSample

set_option maxHeartbeats 3300000 in
theorem exists_compensated_energy_integrated_tail_distance_limits :
    let c := (4/Real.pi)⁻¹
    let a := poissonSwitchVarianceRate/Real.pi^2
    let F (Q : ℕ → ProbabilityMeasure ℝ) (N : ℕ) (x : ℝ) :=
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
      (Q N : Measure ℝ).real (Ioi x)
    let F₃ := F poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw
    let F₅ := F poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw
    let F₇ := F poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw
    ∃ g D H J : ℝ → ℝ,
      (∀ x, HasDerivAt g (D x) x) ∧ (∀ x, HasDerivAt D (H x) x) ∧
      (∀ x, HasDerivAt H (J x) x) ∧ Continuous J ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      let K₃ := c*(a^2/3)*(∫ u, |D u|)
      let K₅ := c*(4*a^3/15)*(∫ u, |H u|)
      let K₇ := c*(8*a^4/175)*(∫ u, |J u|)
      0 < K₃ ∧ 0 < K₅ ∧ 0 < K₇ ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^3*(∫ x, |F₃ N x|)) atTop (𝓝 K₃) ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^5*(∫ x, |F₅ N x|)) atTop (𝓝 K₅) ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^7*(∫ x, |F₇ N x|)) atTop (𝓝 K₇) := by
  intro c a F F₃ F₅ F₇
  obtain ⟨g,D,H,J,hD,hH,hJ,hJC,hTail,hDI,hHI,hJI,hF,h₃,h₅,h₇⟩ :=
    exists_tendsto_integral_abs_compensated_energy_tail_profiles
  obtain ⟨g',D',H',J',hD',hH',hJ',hTail',⟨hDpos,_⟩,⟨hHpos,_⟩,hJpos,_⟩ :=
    exists_bridge_energy_density_derivatives_both_signs
  obtain ⟨_,hDE,hHE,hJE⟩ := eq_of_tail_density_derivatives hD hH hJ hD' hH' hJ' hTail hTail'
  rw [← hDE] at hDpos
  rw [← hHE] at hHpos
  rw [← hJE] at hJpos
  have hPos {P : ℝ → ℝ} (hC : Continuous P) (hI : Integrable P) (hP : ∃ x : ℝ, x > 0 ∧ 0 < P x) :
      0 < ∫ x, |P x| := by
    obtain ⟨x,_,hx⟩ := hP
    exact integral_pos_of_integrable_nonneg_nonzero hC.abs hI.abs
      (fun x ↦ abs_nonneg (P x)) (abs_ne_zero.mpr hx.ne')
  have hDnorm := hPos (continuous_iff_continuousAt.mpr fun x ↦ (hH x).continuousAt) hDI hDpos
  have hHnorm := hPos (continuous_iff_continuousAt.mpr fun x ↦ (hJ x).continuousAt) hHI hHpos
  have hJnorm := hPos hJC hJI hJpos
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 < a := by unfold a; exact div_pos poissonSwitchVarianceRate_pos (by positivity)
  refine ⟨g,D,H,J,hD,hH,hJ,hJC,hTail,by positivity,by positivity,by positivity,?_,?_,?_⟩
  · have h := tendsto_scaled_integral_abs_of_integrated_profile 3 (F:=F₃) (P:=D) (b:= -a^2/3)
      ((eventually_ge_atTop 10).mono fun N hn ↦ (hF N hn).1) hDI hc h₃
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at h
    exact h
  · have h := tendsto_scaled_integral_abs_of_integrated_profile 5 (F:=F₅) (P:=H) (b:=4*a^3/15)
      ((eventually_ge_atTop 10).mono fun N hn ↦ (hF N hn).2.1) hHI hc h₅
    rwa [abs_of_nonneg (by positivity : 0 ≤ 4*a^3/15)] at h
  · have h := tendsto_scaled_integral_abs_of_integrated_profile 7 (F:=F₇) (P:=J) (b:= -8*a^4/175)
      ((eventually_ge_atTop 10).mono fun N hn ↦ (hF N hn).2.2) hJI hc h₇
    have he : -8*a^4/175 = -(8*a^4/175) := by ring
    rwa [he,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 8*a^4/175)] at h

end PlanarPoissonSample

end NHBandPoisson
