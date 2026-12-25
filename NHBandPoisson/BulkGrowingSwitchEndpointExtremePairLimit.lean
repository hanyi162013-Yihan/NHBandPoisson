module

public import NHBandPoisson.PoissonSwitchEndpointExtremePairLimit
public import NHBandPoisson.BulkGrowingSwitchEndpointEmpiricalInverseLimit
public import NHBandPoisson.BulkGrowingCountNormalizedSwitchBridgeExtremePair

/-! The actual signed extrema in both matrix views retain their
common bridge law under fixed upper count-threshold conditioning. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandSwitchEndpointExtremePairLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) (v : Bool) :
    ProbabilityMeasure (ℝ × (Bool → ℝ × ℝ)) :=
  observationLaw (matrixLaw W L) (((measurable_pi_apply v).comp
    (measurable_bandJointSwitchEndpointFluctuation s z r)).prodMk
    (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair s z r))

theorem poissonDiagonalCountNormalizedSwitchBridgePathLaw_map_extremePair :
    poissonDiagonalCountNormalizedSwitchBridgePathLaw.map (fun f b ↦ unitIntervalExtremePair (f b)) =
      poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw := by
  unfold poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw
  rw [← poissonCountNormalizedSwitchBridgePathLimitLaw_map_extremePair]
  apply ProbabilityMeasure.toMeasure_injective
  let point (f : C(unitInterval, ℝ)) (_ : Bool) := f
  let pair (x : ℝ × ℝ) (_ : Bool) := x
  let T (f : Bool → C(unitInterval, ℝ)) (b : Bool) := unitIntervalExtremePair (f b)
  let Q := (poissonCountNormalizedSwitchBridgePathLimitLaw:Measure C(unitInterval, ℝ))
  have hp : Continuous point := continuous_pi fun _ ↦ continuous_id
  have hq : Continuous pair := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := continuous_pi fun b ↦ continuous_unitIntervalExtremePair.comp (continuous_apply b)
  change (Q.map point).map T = (Q.map unitIntervalExtremePair).map pair
  rw [Measure.map_map hT.measurable hp.measurable,
    Measure.map_map hq.measurable continuous_unitIntervalExtremePair.measurable]
  rfl

set_option maxHeartbeats 10000000 in
theorem exists_tendsto_bandGrowingSwitchEndpointExtremePairLaw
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
      ∀ v : Bool, Tendsto (fun n ↦ bandSwitchEndpointExtremePairLaw (W:=W n) (L:=L n)
        (s n) (z n) (r n) v) atTop
        (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)) := by
  intro s
  obtain ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,hEnd,_,hApprox,hLaw⟩ :=
    exists_bandGrowingCountNormalizedSwitchEndpointCDFPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hr₀,hr,hShrink,fun v ↦ ?_⟩
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let A (n : ℕ) (p : Ω) := p.2 n
  have hA n : Measurable (A n) := (measurable_pi_apply n).comp measurable_snd
  let F (n : ℕ) (p : Ω) (j : Bool) (t : unitInterval) :=
    bandJointCountNormalizedRawSwitchBridgeProfile (s n) (z n) (r n) (A n p) j t
  let U (n : ℕ) (p : Ω) := bandJointSwitchEndpointFluctuation (s n) (z n) (r n) (A n p)
  let Z (n : ℕ) (p : Ω) := U n p v
  let T (x : (Bool → ℝ) × (Bool → C(unitInterval, ℝ))) := (x.1 v,x.2)
  have hU n : Measurable (U n) := (measurable_bandJointSwitchEndpointFluctuation _ _ _).comp (hA n)
  have hZ n : Measurable (Z n) := (measurable_pi_apply v).comp (hU n)
  have hT : Continuous T := ((continuous_apply v).comp continuous_fst).prodMk continuous_snd
  have hJoint : Tendsto (fun n ↦ observationLaw P ((hZ n).prodMk (hG n))) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgePathLaw)) := by
    have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hLaw
    rw [show poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw.map T =
      poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgePathLaw from
      poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw_fstEval v] at h
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (P.map (fun p ↦ (U n p,G n p))).map T = P.map (fun p ↦ (Z n p,G n p))
    rw [Measure.map_map hT.measurable ((hU n).prodMk (hG n))]
    rfl
  have hF (n : ℕ) (j : Bool) (t : unitInterval) : Measurable (fun p ↦ F n p j t) := by
    simp_rw [F,← bandSwitchEmpiricalCDF_discrepancy_eq]
    exact (Real.continuous_sqrt.measurable.comp ((measurable_bandSegmentSwitchCountAtNat _ _ _ j).comp (hA n))).mul
      ((measurable_subtype_coe.comp ((measurable_bandSwitchEmpiricalCDF _ _ _ j t).comp (hA n))).sub_const _)
  have hApprox' : ∀ᵐ p ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j t, |F n p j t-G n p j t| < ε := by
    filter_upwards [hApprox] with p hp
    intro ε hε
    filter_upwards [hp ε hε] with n hn j t
    change |bandJointCountNormalizedRawSwitchBridgeProfile (s n) (z n) (r n) (A n p) j t-G n p j t| < ε
    rw [← bandSwitchEmpiricalCDF_discrepancy_eq]
    exact hn j t
  have h := tendsto_jointDyadicExtremePairLaw_of_path_approximation P Z hZ G hG F
    (fun n j m i ↦ hF n j (unitDyadicGrid m i)) (fun n p j ↦ (hEnd n p j).2) hApprox' hJoint
  let R (f : Bool → C(unitInterval, ℝ)) (b : Bool) := unitIntervalExtremePair (f b)
  have hR : Continuous R := continuous_pi fun b ↦ continuous_unitIntervalExtremePair.comp (continuous_apply b)
  have hRead : (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgePathLaw).map
      (fun x ↦ (x.1,R x.2)) = poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw := by
    rw [probabilityMeasure_prod_map_snd _ _ hR.measurable]
    exact congrArg (poissonSwitchGaussianLimitLaw.prod ·) poissonDiagonalCountNormalizedSwitchBridgePathLaw_map_extremePair
  change Tendsto _ atTop (𝓝 ((poissonSwitchGaussianLimitLaw.prod
    poissonDiagonalCountNormalizedSwitchBridgePathLaw).map (fun x ↦ (x.1,R x.2)))) at h
  rw [hRead] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let H (p : Ω) (j : Bool) := unitDyadicExtremePair (F n p j)
  let Y (a : BandMatrix (W n) (L n)) :=
    (bandJointSwitchEndpointFluctuation (s n) (z n) (r n) a v,
      bandJointCountNormalizedRawSwitchBridgeExtremePair (s n) (z n) (r n) a)
  have hY : Measurable Y := ((measurable_pi_apply v).comp (measurable_bandJointSwitchEndpointFluctuation _ _ _)).prodMk
    (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair _ _ _)
  have he : (fun p ↦ (Z n p,H p)) = Y ∘ A n := by
    funext p
    apply Prod.ext
    · rfl
    · funext j
      change unitDyadicExtremePair (bandJointCountNormalizedRawSwitchBridgeProfile (s n) (z n) (r n) (A n p) j) = _
      exact unitDyadicExtremePair_mul_of_nonneg (by positivity) _
  change P.map (fun p ↦ (Z n p,H p)) = (matrixLaw (W n) (L n)).map Y
  rw [he,← Measure.map_map hY (hA n),hSource n]

theorem tendsto_conditioned_bandSwitchExtremePair_given_endpoint_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (v : Bool)
    (hLaw : Tendsto (fun n ↦ bandSwitchEndpointExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v)
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)))
    (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair (s n) (z n) (r n))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}) atTop
      (𝓝 poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw) :=
  tendsto_conditionedObservationLaw_of_gaussian_joint_limit (fun n ↦ matrixLaw (W n) (L n))
    (fun n ↦ (measurable_pi_apply v).comp (measurable_bandJointSwitchEndpointFluctuation (s n) (z n) (r n)))
    (fun n ↦ measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair (s n) (z n) (r n))
    hLaw a

end NHBandPoisson
