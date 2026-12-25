module

public import NHBandPoisson.SwitchQuantileFunctionalLimit
public import NHBandPoisson.EmpiricalInverseJointPathLimit

/-! In the same sample, the scaled empirical CDF and quantile
discrepancies approach opposite bridges. The two matrix views share
the same bridge. The first Boolean selects CDF (false) or quantile (true). -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

def poissonDyadicCountNormalizedSwitchEmpiricalInversePathPair (m n : ℕ) (p : State) :
    Bool × Unit → C(unitInterval, ℝ) :=
  dyadicEmpiricalInversePathPair m (fun _ ↦ Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p))
    (fun _ ↦ poissonSwitchEmpiricalCDF n p)

theorem measurable_poissonDyadicCountNormalizedSwitchEmpiricalInversePathPair (m n : ℕ) :
    Measurable (poissonDyadicCountNormalizedSwitchEmpiricalInversePathPair m n) :=
  measurable_dyadicEmpiricalInversePathPair m
    (fun _ ↦ Real.continuous_sqrt.measurable.comp
      ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal))
    (fun _ ↦ measurable_poissonSwitchEmpiricalCDF n) (fun p _ ↦ monotone_poissonSwitchEmpiricalCDF n p)

def poissonCountNormalizedSwitchEmpiricalInversePathPairLimitLaw :
    ProbabilityMeasure (Bool × Unit → C(unitInterval, ℝ)) :=
  (poissonCountNormalizedSwitchBridgePathLimitLaw.map (fun f (_ : Unit) ↦ f)).map empiricalInverseProxyPair

theorem tendsto_poissonDyadicCountNormalizedSwitchEmpiricalInversePathPairLaw (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonDyadicCountNormalizedSwitchEmpiricalInversePathPair (m n) n))
      atTop (𝓝 poissonCountNormalizedSwitchEmpiricalInversePathPairLimitLaw) := by
  let G (n : ℕ) (p : State) (_ : Unit) := poissonCountNormalizedSwitchBridgePath n p
  let F (n : ℕ) (p : State) (_ : Unit) := poissonSwitchEmpiricalCDF n p
  let r (n : ℕ) (p : State) (_ : Unit) := Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)
  have hG n : Measurable (G n) := Measurable.of_eval fun _ ↦ measurable_poissonCountNormalizedSwitchBridgePath n
  have hA : ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε :=
    ae_eventually_uniform_poissonSwitchEmpiricalCDF_sub_path_lt.mono fun _ hp ε hε ↦
      (hp ε hε).mono fun _ hn _ u ↦ hn u
  exact tendsto_empiricalInversePairPathLaw_of_tight_path_approximation law m hm F
    (fun n p _ ↦ monotone_poissonSwitchEmpiricalCDF n p) r G hG
    (fun n p _ ↦ poissonCountNormalizedSwitchBridgePath_zero_one n p)
    (ae_tendsto_sqrt_poissonLineSwitchCountReal_nat.mono fun _ hp _ ↦ hp) hA
    (fun n _ ↦ Real.continuous_sqrt.measurable.comp
      ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal))
    (fun n _ ↦ measurable_poissonSwitchEmpiricalCDF n)
    (tendsto_poissonCountNormalizedSwitchBridgeReplicatedPathLaw Unit)

end PlanarPoissonSample

def bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair {W L : ℕ} (s : ℝ) (z : ℂ) (r m : ℕ)
    (A : BandMatrix W L) : Bool × Bool → C(unitInterval, ℝ) :=
  dyadicEmpiricalInversePathPair m (fun b ↦ Real.sqrt (bandSegmentSwitchCountAtNat s z r A b))
    (bandSwitchEmpiricalCDF s z r A)

theorem measurable_bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair {W L : ℕ}
    (s : ℝ) (z : ℂ) (r m : ℕ) :
    Measurable (bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair (W:=W) (L:=L) s z r m) :=
  measurable_dyadicEmpiricalInversePathPair m
    (fun b ↦ Real.continuous_sqrt.measurable.comp (measurable_bandSegmentSwitchCountAtNat s z r b))
    (measurable_bandSwitchEmpiricalCDF s z r) (monotone_bandSwitchEmpiricalCDF s z r)

def bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPairLaw {W L : ℕ}
    (s : ℝ) (z : ℂ) (r m : ℕ) : ProbabilityMeasure (Bool × Bool → C(unitInterval, ℝ)) :=
  observationLaw (matrixLaw W L) (measurable_bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair s z r m)

def poissonDiagonalCountNormalizedSwitchEmpiricalInversePathPairLaw :
    ProbabilityMeasure (Bool × Bool → C(unitInterval, ℝ)) :=
  poissonDiagonalCountNormalizedSwitchBridgePathLaw.map empiricalInverseProxyPair

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingDyadicCountNormalizedSwitchEmpiricalInversePathPairLaw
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
      ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
        Tendsto (fun n ↦
          bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPairLaw (W:=W n) (L:=L n) (s n) (z n) (r n) (m n))
          atTop (𝓝 poissonDiagonalCountNormalizedSwitchEmpiricalInversePathPairLaw) := by
  intro s
  obtain ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,hEnd,hRate,hApprox,hLaw⟩ :=
    exists_bandGrowingCountNormalizedSwitchCDFPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hr₀,hr,hShrink,fun m hm ↦ ?_⟩
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let A (n : ℕ) (p : Ω) := p.2 n
  have hA n : Measurable (A n) := (measurable_pi_apply n).comp measurable_snd
  let F (n : ℕ) (p : Ω) (j : Bool) := bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j
  let R (n : ℕ) (p : Ω) (j : Bool) := Real.sqrt (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (A n p) j)
  have h := tendsto_empiricalInversePairPathLaw_of_tight_path_approximation P m hm F
    (fun n p j ↦ monotone_bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j) R G hG hEnd hRate hApprox
    (fun n j ↦ Real.continuous_sqrt.measurable.comp ((measurable_bandSegmentSwitchCountAtNat _ _ _ j).comp (hA n)))
    (fun n j t ↦ (measurable_bandSwitchEmpiricalCDF _ _ _ j t).comp (hA n)) hLaw
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let Y := bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair (W:=W n) (L:=L n) (s n) (z n) (r n) (m n)
  change P.map (Y ∘ A n) = (matrixLaw (W n) (L n)).map Y
  rw [← Measure.map_map (measurable_bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair _ _ _ _) (hA n),hSource n]

end NHBandPoisson
