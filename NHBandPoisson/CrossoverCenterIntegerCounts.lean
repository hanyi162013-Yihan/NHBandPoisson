module

public import NHBandPoisson.CrossoverCenterWindowMoments
public import NHBandPoisson.ProportionalPoissonAllocation

/-! The limiting real-valued window mass agrees almost surely with
the natural-valued count. All its powers are integrable. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem IsCrossoverCenterPointProcess.ae_windowMass_eq_count
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    {B : Set ℂ} (hB : MeasurableSet B) (hBd : Bornology.IsBounded B) :
    ∀ᵐ p ∂(ν:Measure PlanarVagueMeasure),(planarVagueWindowCount B p:ℝ)=p.measure.real B := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 1+L n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  let U (p : PlanarVagueMeasure) := p.restrict B
  let P n := ((crossoverCenterSpectralLaw (l n) n:Measure PlanarVagueMeasure).map U)
  let Q := (ν:Measure PlanarVagueMeasure).map U
  have hU : Measurable U := PlanarVagueMeasure.measurable_restrict hB
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure Q := hQ
  let E := {p : PlanarVagueMeasure | (planarVagueWindowCount univ p:ℝ)=p.measure.real univ}
  let f := E.indicator (1:PlanarVagueMeasure→ℝ)
  have hE : MeasurableSet E := measurableSet_eq_fun
    ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp (measurable_planarVagueWindowCount MeasurableSet.univ))
    (ENNReal.measurable_toReal.comp (PlanarVagueMeasure.measurable_borelMass MeasurableSet.univ))
  have hf : Measurable f := measurable_const.indicator hE
  have hF (p : PlanarVagueMeasure) : |f p|≤1 := by
    by_cases hp : p∈E <;> simp [f,hp]
  have hP : Tendsto (fun n ↦ tvDist (P n) Q) atTop (𝓝 0) := by
    simpa only [P,Q,id_eq] using (hν l id hl tendsto_id hA).2 hB hBd
  have h := tendsto_integral_of_tvDist_tendsto_zero P Q hP hf hF
  have hCfg (p : WindowConfigurationState) : FinitePlanarPoisson.configuration p∈E := by
    have h := crossoverConfiguration_real_univ p
    change ((⌊(FinitePlanarPoisson.configuration p).measure.real univ⌋₊:ℕ):ℝ)=_ 
    rw [h,Nat.floor_natCast]
  have hExpectation (n : ℕ) : (∫ p,f p ∂P n)=1 := by
    change (∫ p,f p ∂(crossoverCenterSpectralLaw (l n) n:Measure PlanarVagueMeasure).map U)=1
    rw [crossoverCenterSpectralLaw_map_restrict _ _ hB,
      integral_map FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable hf.aestronglyMeasurable]
    have hStat (p : WindowConfigurationState) : f (FinitePlanarPoisson.configuration p)=1 := indicator_of_mem (hCfg p) _
    let : IsProbabilityMeasure (bandWindowStateLaw (matrixLaw (1+n) (l n+1))
      (Real.sqrt ((l n+1:ℝ)*(1+n:ℕ))) 0 B) :=
      bandWindowStateLaw_isProbabilityMeasure _ _ _ hB
    simp only [hStat,integral_const,probReal_univ,smul_eq_mul,mul_one]
  simp only [hExpectation] at h
  have hm : (∫ p,f p ∂Q)=1 := tendsto_nhds_unique h tendsto_const_nhds
  unfold f at hm
  rw [integral_indicator_one hE] at hm
  have hμ : Q E=1 := by
    unfold Measure.real at hm
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q E),hm,ENNReal.ofReal_one]
  have hAE : ∀ᵐ p ∂Q,p∈E := by
    rw [ae_iff]
    exact (measure_compl hE (measure_ne_top Q E)).trans (by rw [hμ,measure_univ,tsub_self])
  have hPull := (ae_map_iff hU.aemeasurable hE).1 hAE
  filter_upwards [hPull] with p hp
  have he : (U p).measure.real univ=p.measure.real B :=
    measureReal_restrict_apply_univ B
  change ((⌊(U p).measure.real univ⌋₊:ℕ):ℝ)=(U p).measure.real univ at hp
  rw [he] at hp
  exact hp

theorem IsCrossoverCenterPointProcess.integrable_windowMass_pow
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    {B : Set ℂ} (hB : MeasurableSet B) (hBd : Bornology.IsBounded B) (j : ℕ) :
    Integrable (fun p : PlanarVagueMeasure ↦ (p.measure.real B)^j) (ν:Measure PlanarVagueMeasure) := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 1+L n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  let f (p : PlanarVagueMeasure) := (p.measure.real univ)^j
  have hMeas (D : Set ℂ) (hD : MeasurableSet D) : Measurable (fun p : PlanarVagueMeasure ↦ (p.measure.real D)^j) :=
    (ENNReal.measurable_toReal.comp (PlanarVagueMeasure.measurable_borelMass hD)).pow_const j
  have hf : Measurable f := hMeas univ MeasurableSet.univ
  have hf₀ (p : PlanarVagueMeasure) : 0≤f p := pow_nonneg measureReal_nonneg _
  have hF (p : WindowConfigurationState) : f (FinitePlanarPoisson.configuration p)≤1*(p.1:ℝ)^j := by
    unfold f
    rw [crossoverConfiguration_real_univ,one_mul]
  obtain ⟨hInt,_⟩ := hν.integrable_sq_and_tendsto_integral_window hτ l id hl tendsto_id hA
    hB hBd hf hf₀ j hF
  let U (p : PlanarVagueMeasure) := p.restrict B
  have hU : Measurable U := PlanarVagueMeasure.measurable_restrict hB
  have hI := (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable hU.aemeasurable).mp hInt
  have hObs : Integrable (fun p : PlanarVagueMeasure ↦ ((p.measure.real B)^j)^2) (ν:Measure PlanarVagueMeasure) := by
    change Integrable (fun p ↦ (f (U p))^2) (ν:Measure PlanarVagueMeasure) at hI
    simpa only [f,U,PlanarVagueMeasure.restrict,measureReal_restrict_apply_univ] using hI
  exact ((memLp_two_iff_integrable_sq (hMeas B hB).aestronglyMeasurable).2 hObs).integrable (by norm_num)

end NHBandPoisson
