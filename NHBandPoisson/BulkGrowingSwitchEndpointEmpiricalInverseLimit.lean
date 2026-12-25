module

public import NHBandPoisson.PoissonSwitchEndpointEmpiricalInverseLimit

/-! The empirical and quantile paths in both matrix views retain
their joint bridge limit upon conditioning on the total count. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw_fstEval (v : Bool) :
    poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw.map (fun x ↦ (x.1 v,x.2)) =
      poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgePathLaw := by
  let μ := poissonSwitchGaussianLimitLaw
  let Q := poissonCountNormalizedSwitchBridgePathLimitLaw
  let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
  let J (x : ℝ × C(unitInterval, ℝ)) := ((fun _ : Bool ↦ x.1),d x.2)
  let K (x : (Bool → ℝ) × (Bool → C(unitInterval, ℝ))) := (x.1 v,x.2)
  let T (x : ℝ × C(unitInterval, ℝ)) := (x.1,d x.2)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hJ : Continuous J := (continuous_pi fun _ ↦ continuous_fst).prodMk (hd.comp continuous_snd)
  have hK : Continuous K := ((continuous_apply v).comp continuous_fst).prodMk continuous_snd
  have hEq : μ.prod (Q.map d) = (μ.prod Q).map T :=
    (probabilityMeasure_prod_map_snd μ Q hd.measurable).symm
  change ((μ.prod Q).map J).map K = μ.prod (Q.map d)
  rw [hEq]
  apply ProbabilityMeasure.toMeasure_injective
  change ((((μ.prod Q):Measure (ℝ × C(unitInterval, ℝ))).map J).map K) =
    (((μ.prod Q):Measure (ℝ × C(unitInterval, ℝ))).map T)
  rw [Measure.map_map hK.measurable hJ.measurable]
  rfl

def bandSwitchEndpointEmpiricalInversePathPairLaw {W L : ℕ}
    (s : ℝ) (z : ℂ) (r m : ℕ) (v : Bool) :
    ProbabilityMeasure (ℝ × (Bool × Bool → C(unitInterval, ℝ))) :=
  observationLaw (matrixLaw W L) (((measurable_pi_apply v).comp
    (measurable_bandJointSwitchEndpointFluctuation s z r)).prodMk
      (measurable_bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair s z r m))

set_option maxHeartbeats 10000000 in
theorem exists_tendsto_bandGrowingSwitchEndpointEmpiricalInversePathPairLaw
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
      ∀ (m : ℕ → ℕ), Tendsto m atTop atTop → ∀ v : Bool,
        Tendsto (fun n ↦ bandSwitchEndpointEmpiricalInversePathPairLaw (W:=W n) (L:=L n)
          (s n) (z n) (r n) (m n) v) atTop
          (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchEmpiricalInversePathPairLaw)) := by
  intro s
  obtain ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,hEnd,hRate,hApprox,hLaw⟩ :=
    exists_bandGrowingCountNormalizedSwitchEndpointCDFPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hr₀,hr,hShrink,fun m hm v ↦ ?_⟩
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let A (n : ℕ) (p : Ω) := p.2 n
  have hA n : Measurable (A n) := (measurable_pi_apply n).comp measurable_snd
  let F (n : ℕ) (p : Ω) (j : Bool) := bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j
  let R (n : ℕ) (p : Ω) (j : Bool) := Real.sqrt (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (A n p) j)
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
  have h := tendsto_jointEmpiricalInversePairPathLaw_of_tight_path_approximation P m hm Z hZ F
    (fun n p j ↦ monotone_bandSwitchEmpiricalCDF (s n) (z n) (r n) (A n p) j) R G hG hEnd hRate hApprox
    (fun n j ↦ Real.continuous_sqrt.measurable.comp ((measurable_bandSegmentSwitchCountAtNat _ _ _ j).comp (hA n)))
    (fun n j t ↦ (measurable_bandSwitchEmpiricalCDF _ _ _ j t).comp (hA n)) hJoint
  rw [probabilityMeasure_prod_map_snd _ _ continuous_empiricalInverseProxyPair.measurable] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let Y (a : BandMatrix (W n) (L n)) :=
    (bandJointSwitchEndpointFluctuation (s n) (z n) (r n) a v,
      bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair (s n) (z n) (r n) (m n) a)
  have hY : Measurable Y := ((measurable_pi_apply v).comp
    (measurable_bandJointSwitchEndpointFluctuation _ _ _)).prodMk
    (measurable_bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair _ _ _ _)
  change P.map (Y ∘ A n) = (matrixLaw (W n) (L n)).map Y
  rw [← Measure.map_map hY (hA n),hSource n]

theorem tendsto_conditioned_bandSwitchEmpiricalInversePathPair_given_endpoint_gt
    (W L r m : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (v : Bool)
    (hLaw : Tendsto (fun n ↦ bandSwitchEndpointEmpiricalInversePathPairLaw (W:=W n) (L:=L n)
      (s n) (z n) (r n) (m n) v) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchEmpiricalInversePathPairLaw)))
    (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair (s n) (z n) (r n) (m n))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}) atTop
      (𝓝 poissonDiagonalCountNormalizedSwitchEmpiricalInversePathPairLaw) :=
  tendsto_conditionedObservationLaw_of_gaussian_joint_limit (fun n ↦ matrixLaw (W n) (L n))
    (fun n ↦ (measurable_pi_apply v).comp (measurable_bandJointSwitchEndpointFluctuation (s n) (z n) (r n)))
    (fun n ↦ measurable_bandJointDyadicCountNormalizedSwitchEmpiricalInversePathPair (s n) (z n) (r n) (m n))
    hLaw a

end NHBandPoisson
