module

public import NHBandPoisson.BulkGrowingSwitchEnergyTailCalibration

/-! The Gaussian-calibrated energy probabilities retain the
uniform limit after upper count-threshold conditioning. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

theorem tendsto_poissonSwitchEnergyGivenEndpointFiniteGaussianTailProbabilityLaw
    (a : ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (conditionedObservationLaw law (measurable_poissonCountNormalizedSwitchProfileEnergy n)
      {p | a < poissonSwitchEndpointFluctuation n p}).map
      (poissonSwitchEnergyFiniteGaussianTailProbability (N n))) atTop (𝓝 unitIntervalUniformProbabilityLaw) :=
  tendsto_map_poissonSwitchEnergyFiniteGaussianTailProbability
    (tendsto_conditioned_poissonSwitchEnergy_given_endpoint_gt a) N hN

end PlanarPoissonSample

theorem poissonDiagonalSwitchEndpointEnergyLimitLaw_fstEval (v : Bool) :
    poissonDiagonalSwitchEndpointEnergyLimitLaw.map (fun x ↦ (x.1 v,x.2)) =
      poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw := by
  let μ := poissonSwitchGaussianLimitLaw
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let d (x : ℝ) (_ : Bool) := x
  let J (x : ℝ × ℝ) := (d x.1,d x.2)
  let K (x : (Bool → ℝ) × (Bool → ℝ)) := (x.1 v,x.2)
  let T (x : ℝ × ℝ) := (x.1,d x.2)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hJ : Continuous J := (hd.comp continuous_fst).prodMk (hd.comp continuous_snd)
  have hK : Continuous K := ((continuous_apply v).comp continuous_fst).prodMk continuous_snd
  have hEq : μ.prod (Q.map d) = (μ.prod Q).map T :=
    (probabilityMeasure_prod_map_snd μ Q hd.measurable).symm
  change ((μ.prod Q).map J).map K = μ.prod poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw
  rw [poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw_eq_diagonal,
    show μ.prod (Q.map (fun x _ ↦ x)) = (μ.prod Q).map T from hEq]
  apply ProbabilityMeasure.toMeasure_injective
  change ((((μ.prod Q):Measure (ℝ × ℝ)).map J).map K) = (((μ.prod Q):Measure (ℝ × ℝ)).map T)
  rw [Measure.map_map hK.measurable hJ.measurable]
  rfl

theorem tendsto_conditioned_bandJointSwitchEnergy_given_endpoint_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v : Bool) (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}) atTop
      (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw) := by
  let E (p : (Bool → ℝ) × (Bool → ℝ)) := (p.1 v,p.2)
  have hE : Continuous E := ((continuous_apply v).comp continuous_fst).prodMk continuous_snd
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v
  let F (n : ℕ) (A : BandMatrix (W n) (L n)) := bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A
  have hX n : Measurable (X n) := (measurable_pi_apply v).comp (measurable_bandJointSwitchEndpointFluctuation _ _ _)
  have hF n : Measurable (F n) := measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _
  apply tendsto_conditionedObservationLaw_of_gaussian_joint_limit
    (fun n ↦ matrixLaw (W n) (L n)) hX hF _ a
  have h := (ProbabilityMeasure.continuous_map hE).continuousAt.tendsto.comp hLaw
  rw [show poissonDiagonalSwitchEndpointEnergyLimitLaw.map E =
    poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw from
    poissonDiagonalSwitchEndpointEnergyLimitLaw_fstEval v] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let Y (A : BandMatrix (W n) (L n)) :=
    (bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A,F n A)
  have hY : Measurable Y := (measurable_bandJointSwitchEndpointFluctuation _ _ _).prodMk (hF n)
  let μ := matrixLaw (W n) (L n)
  change (μ.map Y).map E = μ.map (fun A ↦ (X n A,F n A))
  rw [Measure.map_map hE.measurable hY]
  rfl

theorem tendsto_bandSwitchEnergyGivenEndpointFiniteGaussianTailProbabilityLaw
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v : Bool) (a : ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}).map
        (fun g w ↦ poissonSwitchEnergyFiniteGaussianTailProbability (N n) (g w))) atTop
        (𝓝 poissonDiagonalSwitchEnergyTailProbabilityLimitLaw) :=
  tendsto_map_diagonalSwitchEnergyFiniteGaussianTailProbability
    (tendsto_conditioned_bandJointSwitchEnergy_given_endpoint_gt W L r s z hLaw v a) N hN

end NHBandPoisson
