module

public import NHBandPoisson.SwitchEmpiricalInverseJointPathLimit
public import NHBandPoisson.ProfileEnergyObservationLimit

/-! The integrated squared discrepancies of the actual empirical
CDFs and quantiles have a common Brownian bridge energy limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

def poissonCountNormalizedSwitchProfileEnergy (n : ℕ) (p : State) : ℝ :=
  unitIntervalProfileEnergy (Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)) (poissonSwitchEmpiricalCDF n p)

theorem poissonCountNormalizedSwitchProfileEnergy_eq_quantile (n : ℕ) (p : State) :
    poissonCountNormalizedSwitchProfileEnergy n p =
      unitIntervalProfileEnergy (Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)) (poissonSwitchEmpiricalQuantile n p) :=
  unitIntervalProfileEnergy_eq_inverse _ (monotone_poissonSwitchEmpiricalCDF n p)

theorem measurable_poissonCountNormalizedSwitchProfileEnergy (n : ℕ) :
    Measurable (poissonCountNormalizedSwitchProfileEnergy n) :=
  measurable_unitIntervalProfileEnergy
    (Real.continuous_sqrt.measurable.comp ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal))
    (monotone_poissonSwitchEmpiricalCDF n)
    (fun m i ↦ measurable_poissonSwitchEmpiricalCDF n (unitDyadicGrid m i))

def poissonCountNormalizedSwitchBridgeEnergyLimitLaw : ProbabilityMeasure ℝ :=
  poissonCountNormalizedSwitchBridgePathLimitLaw.map unitIntervalPathEnergy

theorem tendsto_poissonCountNormalizedSwitchProfileEnergyLaw :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonCountNormalizedSwitchProfileEnergy n))
      atTop (𝓝 poissonCountNormalizedSwitchBridgeEnergyLimitLaw) := by
  let d (f : C(unitInterval, ℝ)) (_ : Unit) := f
  let G (n : ℕ) (p : State) (_ : Unit) := poissonCountNormalizedSwitchBridgePath n p
  let F (n : ℕ) (p : State) (_ : Unit) := poissonSwitchEmpiricalCDF n p
  let r (n : ℕ) (p : State) (_ : Unit) := Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)
  let Q := poissonCountNormalizedSwitchBridgePathLimitLaw
  let T (g : Unit → C(unitInterval, ℝ)) (j : Unit) := unitIntervalPathEnergy (g j)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := continuous_pi fun j ↦ continuous_unitIntervalPathEnergy.comp (continuous_apply j)
  have hG n : Measurable (G n) := Measurable.of_eval fun _ ↦ measurable_poissonCountNormalizedSwitchBridgePath n
  have hA : ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε :=
    ae_eventually_uniform_poissonSwitchEmpiricalCDF_sub_path_lt.mono fun _ hp ε hε ↦
      (hp ε hε).mono fun _ hn _ u ↦ hn u
  have h := tendsto_profileEnergyLaw_of_tight_path_approximation law F
    (fun n p _ ↦ monotone_poissonSwitchEmpiricalCDF n p) r
    (fun n _ ↦ Real.continuous_sqrt.measurable.comp
      ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal))
    (fun n _ m i ↦ measurable_poissonSwitchEmpiricalCDF n (unitDyadicGrid m i)) G hG hA
    (tendsto_poissonCountNormalizedSwitchBridgeReplicatedPathLaw Unit)
  let E (g : Unit → ℝ) := g ()
  have hE : Continuous E := continuous_apply ()
  change Tendsto _ atTop (𝓝 ((Q.map d).map T)) at h
  have hEq : ((Q.map d).map T).map E = poissonCountNormalizedSwitchBridgeEnergyLimitLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((((Q : Measure C(unitInterval, ℝ)).map d).map T).map E) = (Q:Measure C(unitInterval, ℝ)).map unitIntervalPathEnergy
    rw [Measure.map_map hT.measurable hd.measurable,Measure.map_map hE.measurable (hT.measurable.comp hd.measurable)]
    rfl
  have h' := (ProbabilityMeasure.continuous_map hE).continuousAt.tendsto.comp h
  rw [hEq] at h'
  refine h'.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let A := poissonCountNormalizedSwitchProfileEnergy n
  change (law.map (fun p (_ : Unit) ↦ A p)).map E = law.map A
  rw [Measure.map_map hE.measurable (Measurable.of_eval fun _ ↦ measurable_poissonCountNormalizedSwitchProfileEnergy n)]
  rfl

end PlanarPoissonSample

def bandJointCountNormalizedSwitchProfileEnergy {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  unitIntervalProfileEnergy (Real.sqrt (bandSegmentSwitchCountAtNat s z r A v)) (bandSwitchEmpiricalCDF s z r A v)

theorem bandJointCountNormalizedSwitchProfileEnergy_eq_quantile {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) :
    bandJointCountNormalizedSwitchProfileEnergy s z r A v =
      unitIntervalProfileEnergy (Real.sqrt (bandSegmentSwitchCountAtNat s z r A v)) (bandSwitchEmpiricalQuantile s z r A v) :=
  unitIntervalProfileEnergy_eq_inverse _ (monotone_bandSwitchEmpiricalCDF s z r A v)

theorem measurable_bandJointCountNormalizedSwitchProfileEnergy {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointCountNormalizedSwitchProfileEnergy (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ measurable_unitIntervalProfileEnergy
    (Real.continuous_sqrt.measurable.comp (measurable_bandSegmentSwitchCountAtNat s z r v))
    (fun A ↦ monotone_bandSwitchEmpiricalCDF s z r A v)
    (fun m i ↦ measurable_bandSwitchEmpiricalCDF s z r v (unitDyadicGrid m i))

def bandJointCountNormalizedSwitchProfileEnergyLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCountNormalizedSwitchProfileEnergy s z r)

def poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonDiagonalCountNormalizedSwitchBridgePathLaw.map (fun f b ↦ unitIntervalPathEnergy (f b))

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingCountNormalizedSwitchProfileEnergyLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointCountNormalizedSwitchProfileEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw) := by
  intro s
  obtain ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,_,_,hApprox,hLaw⟩ :=
    exists_bandGrowingCountNormalizedSwitchCDFPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hr₀,hr,hShrink,?_⟩
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let A (n : ℕ) (p : Ω) := p.2 n
  have hA n : Measurable (A n) := (measurable_pi_apply n).comp measurable_snd
  let F (n : ℕ) (p : Ω) (j : Bool) := bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j
  let R (n : ℕ) (p : Ω) (j : Bool) := Real.sqrt (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (A n p) j)
  have h := tendsto_profileEnergyLaw_of_tight_path_approximation P F
    (fun n p j ↦ monotone_bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j) R
    (fun n j ↦ Real.continuous_sqrt.measurable.comp ((measurable_bandSegmentSwitchCountAtNat _ _ _ j).comp (hA n)))
    (fun n j m i ↦ (measurable_bandSwitchEmpiricalCDF _ _ _ j (unitDyadicGrid m i)).comp (hA n)) G hG hApprox hLaw
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let Y := bandJointCountNormalizedSwitchProfileEnergy (W:=W n) (L:=L n) (s n) (z n) (r n)
  change P.map (Y ∘ A n) = (matrixLaw (W n) (L n)).map Y
  rw [← Measure.map_map (measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _) (hA n),hSource n]

end NHBandPoisson
