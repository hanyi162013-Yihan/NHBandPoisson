module

public import CrossoverFiniteTimeInterpolation
public import NHBandPoisson.CrossoverCountFirstMomentTransport
public import NHBandPoisson.CrossoverCenterIntegerCounts
public import NHBandPoisson.PlanarPoissonBorelWindowMean
public import NHBandPoisson.PoissonGrowingWidthDensity

/-! Counting on bounded Borel windows in the critical family. The intensity
is constant throughout the family, so the first-moment transport estimate
upgrades positive-time continuity to convergence in W₁. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

theorem IsCrossoverCenterPointProcess.integral_boundedWindowMass
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure}
    (hν : IsCrossoverCenterPointProcess τ ν)
    {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    (∫ p : PlanarVagueMeasure,p.measure.real B ∂ν)=volume.real B*Real.pi⁻¹ := by
  have hStat (p : PlanarVagueMeasure) : planarLinearStatistic (fun _ ↦ 1) p=p.measure.real univ := by
    simp [planarLinearStatistic,integral_const]
  have h := hν.integral_planarLinearStatistic hτ hB hb
    (f:=fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simp only [hStat,one_mul,crossoverCenterCanonicalFactorialDensity_rankOne] at h
  have hF : Measurable (fun p : PlanarVagueMeasure ↦ p.measure.real univ) :=
    ENNReal.measurable_toReal.comp (PlanarVagueMeasure.measurable_borelMass MeasurableSet.univ)
  have hArea : (windowTupleMeasure (volume.restrict B) 1).real univ=volume.real B := by
    unfold windowTupleMeasure Measure.real
    rw [Measure.pi_univ,Fin.prod_univ_one,Measure.restrict_apply_univ]
  rw [integral_map (PlanarVagueMeasure.measurable_restrict hB).aemeasurable hF.aestronglyMeasurable,
    integral_const,smul_eq_mul,hArea] at h
  change (∫ p : PlanarVagueMeasure,(p.measure.restrict B).real univ ∂ν)=_ at h
  simpa only [Measure.real,Measure.restrict_apply_univ] using h

def crossoverCountReadoutLaw (P : ProbabilityMeasure PlanarVagueMeasure)
    (B : I→Set ℂ) (hB : ∀ i,MeasurableSet (B i)) : ProbabilityMeasure V :=
  ⟨(P:Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B),
    (Measure.isProbabilityMeasure_map_iff (measurable_planarVagueWindowCountVector B hB).aemeasurable).mpr
      inferInstance⟩

theorem crossoverCountFirstMoment_readout (P : ProbabilityMeasure PlanarVagueMeasure)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    crossoverCountFirstMoment (crossoverCountReadoutLaw P B hB:Measure V)=
      ∑ i,∫⁻ p,(planarVagueWindowCount (B i) p:ℝ≥0∞) ∂(P:Measure PlanarVagueMeasure) := by
  change (∫⁻ v,crossoverCountMass v ∂(P:Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B))=_
  rw [lintegral_map Measurable.of_discrete (measurable_planarVagueWindowCountVector B hB)]
  have he (p : PlanarVagueMeasure) : crossoverCountMass (planarVagueWindowCountVector B p)=
      ∑ i,(planarVagueWindowCount (B i) p:ℝ≥0∞) := by
    unfold crossoverCountMass crossoverCountVectorSize
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
    rfl
  simp_rw [he]
  exact lintegral_finsetSum _ fun i _ ↦ (measurable_of_countable _).comp (measurable_planarVagueWindowCount (hB i))

theorem crossoverCountFirstMoment_critical {τ : ℝ} (hτ : 0<τ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i)) :
    crossoverCountFirstMoment (crossoverCountReadoutLaw (crossoverCenterPointProcessLaw hτ) B hB:Measure V)=
      ∑ i,ENNReal.ofReal (volume.real (B i)*Real.pi⁻¹) := by
  let ν := crossoverCenterPointProcessLaw hτ
  have hν := isCrossoverCenterPointProcessLaw hτ
  rw [crossoverCountFirstMoment_readout]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Integrable (fun p : PlanarVagueMeasure ↦ p.measure.real (B i)) (ν:Measure PlanarVagueMeasure) := by
    simpa only [pow_one] using hν.integrable_windowMass_pow hτ (hB i) (hb i) 1
  rw [← hν.integral_boundedWindowMass hτ (hB i) (hb i),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ measureReal_nonneg)]
  apply lintegral_congr_ae
  filter_upwards [hν.ae_windowMass_eq_count hτ (hB i) (hb i)] with p hp
  rw [← hp,ENNReal.ofReal_natCast]

theorem crossoverCountFirstMoment_piInverse
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i)) :
    crossoverCountFirstMoment (crossoverCountReadoutLaw piInversePlanarPoissonLaw B hB:Measure V)=
      ∑ i,ENNReal.ofReal (volume.real (B i)*Real.pi⁻¹) := by
  rw [crossoverCountFirstMoment_readout]
  apply Finset.sum_congr rfl
  intro i _
  have hfin : volume (B i) ≠ ∞ := ((measure_mono subset_closure).trans_lt (hb i).isCompact_closure.measure_lt_top).ne
  rw [← lintegral_map (measurable_of_countable (fun n : ℕ ↦ (n:ℝ≥0∞)))
    (measurable_planarVagueWindowCount (hB i)),piInversePlanarPoissonLaw,
    map_proportionalPlanarPoissonLaw_planarVagueWindowCount _ (hB i) (hb i),
    lintegral_natCast_poissonMeasure,ENNReal.coe_mul,ENNReal.coe_toNNReal hfin,
    ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal hfin,mul_comm]
  rfl

theorem tendsto_crossoverCountReadout_of_window
    (P : ℕ→ProbabilityMeasure PlanarVagueMeasure) (Q : ProbabilityMeasure PlanarVagueMeasure)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (h : Tendsto (fun n ↦ crossoverWindowDistance (⋃ i,B i) (P n) Q) atTop (𝓝 0)) :
    Tendsto (fun n ↦ crossoverCountReadoutLaw (P n) B hB) atTop (𝓝 (crossoverCountReadoutLaw Q B hB)) := by
  let U (p : PlanarVagueMeasure) := p.restrict (⋃ i,B i)
  let F := planarVagueWindowCountVector B
  have hU : Measurable U := PlanarVagueMeasure.measurable_restrict (MeasurableSet.iUnion hB)
  have hF : Measurable F := measurable_planarVagueWindowCountVector B hB
  have he : F ∘ U=F := by
    funext p i
    change ⌊((p.measure.restrict (⋃ j,B j)) (B i)).toReal⌋₊=⌊(p.measure (B i)).toReal⌋₊
    rw [Measure.restrict_apply (hB i),inter_eq_left.mpr (subset_iUnion B i)]
  apply probabilityMeasure_tendsto_of_tvDist_tendsto_zero
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h
  have hmp := tvDist_map_le_of_measurable ((P n:Measure PlanarVagueMeasure).map U)
    ((Q:Measure PlanarVagueMeasure).map U) hF
  rw [Measure.map_map hF hU,Measure.map_map hF hU,he] at hmp
  exact hmp

/-- Continuity in W₁ at every positive time for counts on any finite
family of bounded Borel windows. -/
theorem eventually_exists_crossoverCountCoupling_positive_time
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) {τ₀ : ℝ} (h₀ : 0<τ₀) (ht : Tendsto τ atTop (𝓝 τ₀))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=(crossoverCountReadoutLaw (crossoverCenterPointProcessLaw (hτ n)) B hB:Measure V) ∧
      Γ.map Prod.snd=(crossoverCountReadoutLaw (crossoverCenterPointProcessLaw h₀) B hB:Measure V) ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)<ENNReal.ofReal ε := by
  let P n := crossoverCenterPointProcessLaw (hτ n)
  let Q := crossoverCenterPointProcessLaw h₀
  have h := tendsto_crossoverCountReadout_of_window P Q hB
    (tendsto_tvDist_crossoverCenterPointProcessLaw_aspect τ hτ h₀ ht
      (MeasurableSet.iUnion hB) (Bornology.isBounded_iUnion.mpr hb))
  apply eventually_exists_crossoverCountCoupling_of_firstMoments
    (fun n ↦ (crossoverCountReadoutLaw (P n) B hB:Measure V))
    (fun _ ↦ (crossoverCountReadoutLaw Q B hB:Measure V)) (crossoverCountReadoutLaw Q B hB:Measure V)
    _ _ (fun _ ↦ tendsto_const_nhds) _ tendsto_const_nhds hε
  · rw [crossoverCountFirstMoment_critical h₀ hB hb]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  · exact fun v ↦ ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (by simp)
  · simp_rw [P,Q,crossoverCountFirstMoment_critical _ hB hb]
    exact tendsto_const_nhds

end NHBandPoisson
