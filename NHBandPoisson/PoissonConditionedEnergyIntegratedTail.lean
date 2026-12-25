module

public import NHBandPoisson.UniformDominatedIntegralError
public import NHBandPoisson.PoissonSwitchEndpointConditionedEnergyMean
public import NHBandPoisson.SwitchEnergyUniformConditioningLevel
public import NHBandPoisson.ClippedRealProbabilityLaw
public import NHBandPoisson.SwitchProfileEnergyLaplaceLimit

/-! The finite Poisson energies have uniform inverse-square tail bounds.
Under count conditioning these give integrated tail convergence,
uniformly over every upper-bounded range of conditioning levels. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem measureReal_Ioi_eq_one_of_ae_nonneg
    (P : ProbabilityMeasure ℝ) (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {t : ℝ} (ht : t < 0) :
    (P : Measure ℝ).real (Ioi t) = 1 := by
  have h := measureReal_congr (μ:=(P : Measure ℝ))
    (s:=Ioi t) (t:=univ) (hP.mono fun x hx ↦ propext ⟨fun _ ↦ mem_univ x,fun _ ↦ ht.trans_le hx⟩)
  rw [h,probReal_univ]

theorem measureReal_Ioi_conditionedObservationLaw_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hF : Measurable F) {E : Set Ω} (hE : 0 < μ.real E) (t : ℝ) :
    (conditionedObservationLaw μ hF E : Measure ℝ).real (Ioi t) ≤
      μ.real {p | t < F p}/μ.real E := by
  have hNZ : μ E ≠ 0 := fun he ↦ hE.ne' (by simp [measureReal_def,he])
  rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hF hNZ,measureReal_def,
    Measure.map_apply hF measurableSet_Ioi]
  let A := {p | t < F p}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hF
  change ((cond μ E) A).toReal ≤ μ.real A/μ.real E
  rw [cond_apply' hA,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ A)
    (measure_mono inter_subset_right)) (inv_nonneg.mpr measureReal_nonneg)

namespace PlanarPoissonSample

def poissonSwitchEnergyGivenEndpointLaw (n : ℕ) (a : ℝ) : ProbabilityMeasure ℝ :=
  conditionedObservationLaw law (measurable_poissonCountNormalizedSwitchProfileEnergy n)
    {p | a < poissonSwitchEndpointFluctuation n p}

theorem ae_nonneg_poissonSwitchEnergyGivenEndpointLaw (n : ℕ) (a : ℝ) :
    ∀ᵐ x ∂(poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ), 0 ≤ x := by
  let E := {p : State | a < poissonSwitchEndpointFluctuation n p}
  let F := poissonCountNormalizedSwitchProfileEnergy n
  have hF := measurable_poissonCountNormalizedSwitchProfileEnergy n
  have hP (μ : Measure State) : ∀ᵐ x ∂μ.map F, 0 ≤ x :=
    (ae_map_iff hF.aemeasurable measurableSet_Ici).mpr (ae_of_all _ (poissonCountNormalizedSwitchProfileEnergy_nonneg n))
  by_cases hz : law E = 0
  · have he : (poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ) = law.map F := by
      change (conditionedObservationLaw law hF E : Measure ℝ) = _
      simp [conditionedObservationLaw,hz,observationLaw,F]
    rw [he]
    exact hP law
  · have he : (poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ) = (cond law E).map F :=
      conditionedObservationLaw_toMeasure_of_ne_zero law hF hz
    rw [he]
    exact hP (cond law E)

set_option maxHeartbeats 3500000 in
theorem eventually_uniform_poissonSwitchEnergyGivenEndpoint_integrated_tail
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ≤ B,
      let F (t : ℝ) := (poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Ioi t) -
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi t)
      Integrable F ∧ (∫ t, |F t|) < ε := by
  let P := poissonSwitchEnergyGivenEndpointLaw
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let E (n : ℕ) (a : ℝ) := {p : State | a < poissonSwitchEndpointFluctuation n p}
  let b := (poissonSwitchGaussianLimitLaw : Measure ℝ).real (Ioi B)/2
  have hb : 0 < b := half_pos (measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos B)
  have hMass : ∀ᶠ n in atTop, ∀ a ≤ B, b ≤ law.real (E n a) := by
    have h := (tendsto_measureReal_poissonSwitchEndpoint_gt B).eventually
      (lt_mem_nhds (half_lt_self (measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos B)))
    filter_upwards [h] with n hn a ha
    exact hn.le.trans (measureReal_mono fun p hp ↦ ha.trans_lt hp)
  obtain ⟨K,hK,hBound⟩ := exists_measureReal_poissonCountNormalizedSwitchProfileEnergy_gt_le
  let g := inverseSquareTailMajorant (K/b)
  let G := (Ici (0:ℝ)).indicator g
  have hG : Integrable G := by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    change Integrable g (volume.restrict (Ici (0:ℝ)))
    rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a:=(0:ℝ)))]
    exact integrableOn_inverseSquareTailMajorant _
  have hg₀ (t : ℝ) : 0 ≤ g t := by
    unfold g inverseSquareTailMajorant
    split_ifs <;> positivity
  have hG₀ (t : ℝ) : 0 ≤ G t := (indicator_nonneg fun x _ ↦ hg₀ x) t
  have hDom : ∀ᶠ n in atTop, ∀ a ≤ B, ∀ t ≥ (0:ℝ), (P n a : Measure ℝ).real (Ioi t) ≤ g t := by
    filter_upwards [hMass] with n hn a ha t ht
    by_cases hs : t ≤ 1
    · simpa only [g,inverseSquareTailMajorant,ite_eq_left hs] using
        (measureReal_le_one : (P n a : Measure ℝ).real (Ioi t) ≤ 1)
    · have hM := hn a ha
      have hP := measureReal_Ioi_conditionedObservationLaw_le law
        (measurable_poissonCountNormalizedSwitchProfileEnergy n) (hb.trans_le hM) t
      unfold g inverseSquareTailMajorant
      rw [ite_eq_right hs]
      calc
        _ ≤ law.real {p | t < poissonCountNormalizedSwitchProfileEnergy n p}/law.real (E n a) := hP
        _ ≤ (K/t^2)/law.real (E n a) := div_le_div_of_nonneg_right (hBound n t (by linarith)) (hb.trans_le hM).le
        _ ≤ (K/t^2)/b := div_le_div_of_nonneg_left (by positivity) hb hM
        _ = (K/b)/t^2 := by ring
  have hQ (t : ℝ) (ht : 0 ≤ t) : (Q : Measure ℝ).real (Ioi t) ≤ g t := by
    have h := tendsto_measureReal_Ioi_of_tendsto_of_singleton_null
      (tendsto_conditioned_poissonSwitchEnergy_given_endpoint_gt B)
      (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton t)
    exact le_of_tendsto h (hDom.mono fun n hn ↦ hn B le_rfl t ht)
  let F (n : ℕ) (a : Iic B) (t : ℝ) := (P n a : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)
  have hInt := eventually_uniform_integral_abs_of_uniform_of_dominated
    (F:=F) hG hG₀
    (fun n a ↦ ((measurable_measureReal_Ioi (P n a : Measure ℝ)).sub
      (measurable_measureReal_Ioi (Q : Measure ℝ))).aestronglyMeasurable) ?_ ?_ ε hε
  · filter_upwards [hInt] with n hn a ha
    exact hn ⟨a,ha⟩
  · filter_upwards [hDom] with n hn a
    apply ae_of_all
    intro t
    rcases le_or_gt 0 t with ht | ht
    · have hp := hn (a:ℝ) a.2 t ht
      have hq := hQ t ht
      have hp₀ : 0 ≤ (P n a : Measure ℝ).real (Ioi t) := measureReal_nonneg
      have hq₀ : 0 ≤ (Q : Measure ℝ).real (Ioi t) := measureReal_nonneg
      unfold F G
      rw [indicator_of_mem (show t ∈ Ici (0:ℝ) from ht)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · unfold F
      rw [measureReal_Ioi_eq_one_of_ae_nonneg (P n a) (ae_nonneg_poissonSwitchEnergyGivenEndpointLaw n a) ht,
        measureReal_Ioi_eq_one_of_ae_nonneg Q ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg ht,
        sub_self,abs_zero]
      exact hG₀ t
  · intro η hη
    filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_gt_of_upper_level B hη]
      with n hn a t
    exact (hn a a.2 t).le

end PlanarPoissonSample

end NHBandPoisson
