module

public import NHBandPoisson.PoissonSwitchEndpointEnergyLimit
public import NHBandPoisson.BulkGrowingSwitchQuantileCoupling

/-! The endpoint fluctuation and integrated squared discrepancy
have a product limit shared by both finite matrix views. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointSwitchEndpointEnergyLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure ((Bool → ℝ) × (Bool → ℝ)) :=
  observationLaw (matrixLaw W L)
    ((measurable_bandJointSwitchEndpointFluctuation s z r).prodMk
      (measurable_bandJointCountNormalizedSwitchProfileEnergy s z r))

def poissonDiagonalSwitchEndpointEnergyLimitLaw : ProbabilityMeasure ((Bool → ℝ) × (Bool → ℝ)) :=
  (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw).map
    (fun x ↦ (fun _ ↦ x.1,fun _ ↦ x.2))

set_option maxHeartbeats 10000000 in
theorem exists_tendsto_bandGrowingSwitchEndpointEnergyLaw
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
      Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw) := by
  intro s
  obtain ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,_,_,hApprox,hLaw⟩ :=
    exists_bandGrowingCountNormalizedSwitchEndpointCDFPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hr₀,hr,hShrink,?_⟩
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let A (n : ℕ) (p : Ω) := p.2 n
  have hA n : Measurable (A n) := (measurable_pi_apply n).comp measurable_snd
  let F (n : ℕ) (p : Ω) (j : Bool) := bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j
  let R (n : ℕ) (p : Ω) (j : Bool) := Real.sqrt (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (A n p) j)
  let Z (n : ℕ) (p : Ω) := bandJointSwitchEndpointFluctuation (s n) (z n) (r n) (A n p)
  have hZ n : Measurable (Z n) := (measurable_bandJointSwitchEndpointFluctuation _ _ _).comp (hA n)
  let Q := poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw
  let T (x : (Bool → ℝ) × (Bool → C(unitInterval, ℝ))) :=
    (x.1,fun j ↦ unitIntervalPathEnergy (x.2 j))
  have h := tendsto_jointProfileEnergyLaw_of_tight_path_approximation P F
    (fun n p j ↦ monotone_bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j) R
    (fun n j ↦ Real.continuous_sqrt.measurable.comp ((measurable_bandSegmentSwitchCountAtNat _ _ _ j).comp (hA n)))
    (fun n j m i ↦ (measurable_bandSwitchEmpiricalCDF _ _ _ j (unitDyadicGrid m i)).comp (hA n))
    G hG Z hZ hApprox hLaw
  have hLimit : Q.map T = poissonDiagonalSwitchEndpointEnergyLimitLaw := by
    unfold Q poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw poissonDiagonalSwitchEndpointEnergyLimitLaw
    rw [show poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw =
      (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw).map
        (fun x ↦ (x.1,unitIntervalPathEnergy x.2)) from
      (probabilityMeasure_prod_map_snd _ _ continuous_unitIntervalPathEnergy.measurable).symm]
    apply ProbabilityMeasure.toMeasure_injective
    let μ := ((poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw):
      Measure (ℝ × C(unitInterval, ℝ)))
    let J (x : ℝ × C(unitInterval, ℝ)) := ((fun _ : Bool ↦ x.1),fun _ : Bool ↦ x.2)
    let K (x : ℝ × ℝ) := ((fun _ : Bool ↦ x.1),fun _ : Bool ↦ x.2)
    let B (x : ℝ × C(unitInterval, ℝ)) := (x.1,unitIntervalPathEnergy x.2)
    have hJ : Continuous J := (continuous_pi fun _ ↦ continuous_fst).prodMk (continuous_pi fun _ ↦ continuous_snd)
    have hK : Continuous K := (continuous_pi fun _ ↦ continuous_fst).prodMk (continuous_pi fun _ ↦ continuous_snd)
    have hB : Continuous B := continuous_fst.prodMk (continuous_unitIntervalPathEnergy.comp continuous_snd)
    have hT : Continuous T := continuous_fst.prodMk (continuous_pi fun j ↦
      continuous_unitIntervalPathEnergy.comp ((continuous_apply j).comp continuous_snd))
    change (μ.map J).map T = (μ.map B).map K
    rw [Measure.map_map hT.measurable hJ.measurable,Measure.map_map hK.measurable hB.measurable]
    rfl
  change Tendsto _ atTop (𝓝 (Q.map T)) at h
  rw [hLimit] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let Y (a : BandMatrix (W n) (L n)) :=
    (bandJointSwitchEndpointFluctuation (s n) (z n) (r n) a,
      bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) a)
  have hY : Measurable Y := (measurable_bandJointSwitchEndpointFluctuation _ _ _).prodMk
    (measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _)
  change P.map (Y ∘ A n) = (matrixLaw (W n) (L n)).map Y
  rw [← Measure.map_map hY (hA n),hSource n]

end NHBandPoisson
