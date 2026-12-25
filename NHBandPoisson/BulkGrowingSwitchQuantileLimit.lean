module

public import NHBandPoisson.BulkGrowingSwitchQuantileCoupling

/-! At any finite family of levels, the quantile fluctuations from
both matrix views converge to evaluations of the same scaled bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointCountNormalizedSwitchQuantileEval {W L : ℕ} {I : Type*}
    (s : ℝ) (z : ℂ) (r : ℕ) (t : I → unitInterval) (A : BandMatrix W L) (i : Bool × I) : ℝ :=
  bandCountNormalizedSwitchQuantileDiscrepancy s z r A i.1 (t i.2)

theorem measurable_bandJointCountNormalizedSwitchQuantileEval {W L : ℕ} {I : Type*}
    (s : ℝ) (z : ℂ) (r : ℕ) (t : I → unitInterval) :
    Measurable (bandJointCountNormalizedSwitchQuantileEval (W:=W) (L:=L) s z r t) :=
  Measurable.of_eval fun i ↦ measurable_bandCountNormalizedSwitchQuantileDiscrepancy s z r i.1 (t i.2)

def bandJointCountNormalizedSwitchQuantileEvalLaw {W L : ℕ} {I : Type*}
    (s : ℝ) (z : ℂ) (r : ℕ) (t : I → unitInterval) : ProbabilityMeasure (Bool × I → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCountNormalizedSwitchQuantileEval s z r t)

def poissonDiagonalCountNormalizedSwitchBridgeEvalLaw {I : Type*}
    (t : I → unitInterval) : ProbabilityMeasure (Bool × I → ℝ) :=
  poissonDiagonalCountNormalizedSwitchBridgePathLaw.map (fun f i ↦ f i.1 (t i.2))

set_option maxHeartbeats 8000000 in
theorem exists_tendsto_bandGrowingCountNormalizedSwitchQuantileEvalLaw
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
      ∀ {I : Type} [Fintype I] (t : I → unitInterval),
        Tendsto (fun n ↦ bandJointCountNormalizedSwitchQuantileEvalLaw (W:=W n) (L:=L n) (s n) (z n) (r n) t)
          atTop (𝓝 (poissonDiagonalCountNormalizedSwitchBridgeEvalLaw t)) := by
  intro s
  obtain ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,hEnd,hRate,hApprox,hLaw⟩ :=
    exists_bandGrowingCountNormalizedSwitchCDFPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hr₀,hr,hShrink,?_⟩
  intro I _ t
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let A (n : ℕ) (p : Ω) := p.2 n
  have hA n : Measurable (A n) := (measurable_pi_apply n).comp measurable_snd
  let e (n : ℕ) := bandJointCountNormalizedSwitchQuantileEval (W:=W n) (L:=L n) (s n) (z n) (r n) t
  have he n : Measurable (e n) := measurable_bandJointCountNormalizedSwitchQuantileEval _ _ _ _
  let F (n : ℕ) (p : Ω) (i : Bool × I) := bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) i.1
  let R (n : ℕ) (p : Ω) (i : Bool × I) := Real.sqrt (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (A n p) i.1)
  have h := tendsto_quantileObservationLaw_of_tight_path_approximation P (fun i : Bool × I ↦ t i.2) Prod.fst F
    (fun n p i ↦ monotone_bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) i.1) R G hG hEnd
    (hRate.mono fun _ hp i ↦ hp i.1)
    (hApprox.mono fun _ hp ε hε ↦ (hp ε hε).mono fun _ hn i u ↦ hn i.1 u)
    (fun n ↦ (he n).comp (hA n)) hLaw
  have hEq : poissonDiagonalCountNormalizedSwitchBridgePathLaw.map
      (fun f (i : Bool × I) ↦ -f i.1 (t i.2)) = poissonDiagonalCountNormalizedSwitchBridgeEvalLaw t := by
    apply ProbabilityMeasure.toMeasure_injective
    let Q := (poissonDiagonalCountNormalizedSwitchBridgePathLaw : Measure (Bool → C(unitInterval, ℝ)))
    let E (f : Bool → C(unitInterval, ℝ)) (i : Bool × I) := f i.1 (t i.2)
    let N (f : Bool → C(unitInterval, ℝ)) := -f
    have hE : Measurable E := measurable_pi_iff.mpr fun i ↦
      (ContinuousMap.measurable_eval (t i.2)).comp (measurable_pi_apply i.1)
    have hN : Measurable N := continuous_neg.measurable
    have hS : Q.map N = Q := congrArg ProbabilityMeasure.toMeasure
      poissonDiagonalCountNormalizedSwitchBridgePathLaw_map_neg
    change Q.map (E ∘ N) = Q.map E
    rw [← Measure.map_map hE hN,hS]
  rw [hEq] at h
  refine h.congr (fun n ↦ ProbabilityMeasure.toMeasure_injective ?_)
  change P.map (e n ∘ A n) = (matrixLaw (W n) (L n)).map (e n)
  rw [← Measure.map_map (he n) (hA n),hSource n]

end NHBandPoisson
