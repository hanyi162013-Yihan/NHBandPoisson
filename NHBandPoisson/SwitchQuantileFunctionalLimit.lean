module

public import NHBandPoisson.BulkGrowingSwitchQuantileLimit
public import NHBandPoisson.QuantileFunctionalLimit

/-! The linearly interpolated switch quantile processes in the
Poisson model and in both matrix views have functional bridge limits. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

def poissonDyadicCountNormalizedSwitchQuantilePath (m n : ℕ) (p : State) : C(unitInterval, ℝ) :=
  unitDyadicLinearInterpolant m (poissonCountNormalizedSwitchQuantileDiscrepancy n p)

theorem measurable_poissonDyadicCountNormalizedSwitchQuantilePath (m n : ℕ) :
    Measurable (poissonDyadicCountNormalizedSwitchQuantilePath m n) :=
  measurable_unitDyadicLinearInterpolant m (measurable_poissonCountNormalizedSwitchQuantileDiscrepancy n)

set_option maxHeartbeats 8500000 in
theorem tendsto_poissonDyadicCountNormalizedSwitchQuantilePathLaw (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonDyadicCountNormalizedSwitchQuantilePath (m n) n))
      atTop (𝓝 poissonCountNormalizedSwitchBridgePathLimitLaw) := by
  let d (f : C(unitInterval, ℝ)) (_ : Unit) := f
  let G (n : ℕ) (p : State) := d (poissonCountNormalizedSwitchBridgePath n p)
  let F (n : ℕ) (p : State) (_ : Unit) := poissonSwitchEmpiricalCDF n p
  let r (n : ℕ) (p : State) (_ : Unit) := Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)
  let Q := poissonCountNormalizedSwitchBridgePathLimitLaw
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hG n : Measurable (G n) := hd.measurable.comp (measurable_poissonCountNormalizedSwitchBridgePath n)
  have hLaw : Tendsto (fun n ↦ observationLaw law (hG n)) atTop (𝓝 (Q.map d)) :=
    tendsto_poissonCountNormalizedSwitchBridgeReplicatedPathLaw Unit
  have hA : ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε :=
    ae_eventually_uniform_poissonSwitchEmpiricalCDF_sub_path_lt.mono fun _ hp ε hε ↦
      (hp ε hε).mono fun _ hn _ u ↦ hn u
  have h := tendsto_dyadicQuantilePathLaw_of_tight_path_approximation law m hm F
    (fun n p _ ↦ monotone_poissonSwitchEmpiricalCDF n p) r G hG
    (fun n p _ ↦ poissonCountNormalizedSwitchBridgePath_zero_one n p)
    (ae_tendsto_sqrt_poissonLineSwitchCountReal_nat.mono fun _ hp _ ↦ hp) hA
    (fun n _ t ↦ measurable_poissonCountNormalizedSwitchQuantileDiscrepancy n t) hLaw
  let E (g : Unit → C(unitInterval, ℝ)) := g ()
  have hE : Continuous E := continuous_apply ()
  let N (g : Unit → C(unitInterval, ℝ)) := -g
  have hN : Measurable N := continuous_neg.measurable
  have hLimit : ((Q.map d).map N).map E = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    have he : E ∘ (N ∘ d) = (fun f : C(unitInterval, ℝ) ↦ -f) := rfl
    change (((Q : Measure C(unitInterval, ℝ)).map d).map N).map E = _
    rw [Measure.map_map hN hd.measurable,Measure.map_map hE.measurable (hN.comp hd.measurable),he]
    exact congrArg ProbabilityMeasure.toMeasure poissonCountNormalizedSwitchBridgePathLimitLaw_map_neg
  change Tendsto (fun n ↦ observationLaw law (hd.measurable.comp
    (measurable_poissonDyadicCountNormalizedSwitchQuantilePath (m n) n))) atTop (𝓝 ((Q.map d).map N)) at h
  have h' := (ProbabilityMeasure.continuous_map hE).continuousAt.tendsto.comp h
  rw [hLimit] at h'
  refine h'.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let A := poissonDyadicCountNormalizedSwitchQuantilePath (m n) n
  change (law.map (d ∘ A)).map E = law.map A
  rw [Measure.map_map hE.measurable (hd.measurable.comp
    (measurable_poissonDyadicCountNormalizedSwitchQuantilePath (m n) n))]
  rfl

end PlanarPoissonSample

def bandJointDyadicCountNormalizedSwitchQuantilePath {W L : ℕ} (s : ℝ) (z : ℂ) (r m : ℕ)
    (A : BandMatrix W L) (b : Bool) : C(unitInterval, ℝ) :=
  unitDyadicLinearInterpolant m (bandCountNormalizedSwitchQuantileDiscrepancy s z r A b)

theorem measurable_bandJointDyadicCountNormalizedSwitchQuantilePath {W L : ℕ}
    (s : ℝ) (z : ℂ) (r m : ℕ) :
    Measurable (bandJointDyadicCountNormalizedSwitchQuantilePath (W:=W) (L:=L) s z r m) :=
  Measurable.of_eval fun b ↦ measurable_unitDyadicLinearInterpolant m
    (measurable_bandCountNormalizedSwitchQuantileDiscrepancy s z r b)

def bandJointDyadicCountNormalizedSwitchQuantilePathLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r m : ℕ) :
    ProbabilityMeasure (Bool → C(unitInterval, ℝ)) :=
  observationLaw (matrixLaw W L) (measurable_bandJointDyadicCountNormalizedSwitchQuantilePath s z r m)

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingDyadicCountNormalizedSwitchQuantilePathLaw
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
        Tendsto (fun n ↦ bandJointDyadicCountNormalizedSwitchQuantilePathLaw (W:=W n) (L:=L n) (s n) (z n) (r n) (m n))
          atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgePathLaw) := by
  intro s
  obtain ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,hEnd,hRate,hApprox,hLaw⟩ :=
    exists_bandGrowingCountNormalizedSwitchCDFPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hr₀,hr,hShrink,fun m hm ↦ ?_⟩
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let A (n : ℕ) (p : Ω) := p.2 n
  have hA n : Measurable (A n) := (measurable_pi_apply n).comp measurable_snd
  let F (n : ℕ) (p : Ω) (j : Bool) := bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j
  let R (n : ℕ) (p : Ω) (j : Bool) := Real.sqrt (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (A n p) j)
  have h := tendsto_dyadicQuantilePathLaw_of_tight_path_approximation P m hm F
    (fun n p j ↦ monotone_bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j) R G hG hEnd hRate hApprox
    (fun n j t ↦ (measurable_bandCountNormalizedSwitchQuantileDiscrepancy (s n) (z n) (r n) j t).comp (hA n)) hLaw
  rw [poissonDiagonalCountNormalizedSwitchBridgePathLaw_map_neg] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let Y := bandJointDyadicCountNormalizedSwitchQuantilePath (W:=W n) (L:=L n) (s n) (z n) (r n) (m n)
  change P.map (Y ∘ A n) = (matrixLaw (W n) (L n)).map Y
  rw [← Measure.map_map (measurable_bandJointDyadicCountNormalizedSwitchQuantilePath _ _ _ _) (hA n),hSource n]

end NHBandPoisson
