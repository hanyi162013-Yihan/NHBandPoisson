module

public import NHBandPoisson.SwitchEndpointEnergyJointTailLimit
public import NHBandPoisson.GaussianPositiveIntervalLowerBound
public import NHBandPoisson.WeakConditioningNullFrontier

/-! Conditioning on an above-threshold total count fluctuation
preserves the independent limiting bridge and energy laws. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos (a : ℝ) :
    0 < (poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a) := by
  let v := poissonSwitchVarianceRate.toNNReal
  let r := max 0 a
  have hr : 0 ≤ r := le_max_left _ _
  have ha : a ≤ r := le_max_right _ _
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr poissonSwitchVarianceRate_pos).ne'
  have hSub : Icc (r+1) (r+2) ⊆ Ioi a := by
    intro x hx
    have hx' : r+1 ≤ x := hx.1
    exact show a < x by linarith
  have hL := gaussianReal_zero_Icc_lower_bound hv (show 0 ≤ r+1 by linarith) (show r+1 ≤ r+2 by linarith)
  rw [show r+2-(r+1) = 1 by ring,mul_one] at hL
  exact (gaussianPDFReal_pos _ _ _ hv).trans_le (hL.trans (measureReal_mono hSub))

theorem tendsto_conditionedObservationLaw_of_gaussian_joint_limit {Ω : ℕ → Type*} {Y : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MetricSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {F : ∀ n, Ω n → Y}
    (hX : ∀ n, Measurable (X n)) (hF : ∀ n, Measurable (F n))
    {Q : ProbabilityMeasure Y}
    (h : Tendsto (fun n ↦ observationLaw (μ n) ((hX n).prodMk (hF n))) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod Q))) (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw (μ n) (hF n) {p | a < X n p}) atTop (𝓝 Q) := by
  let P (n : ℕ) := observationLaw (μ n) ((hX n).prodMk (hF n))
  let A := poissonSwitchGaussianLimitLaw
  let E := Ioi a ×ˢ (univ : Set Y)
  have hE : MeasurableSet E := measurableSet_Ioi.prod MeasurableSet.univ
  have hNull : ((A.prod Q):Measure (ℝ × Y)) (frontier E) = 0 := by
    change (A:Measure ℝ).prod (Q:Measure Y) (frontier (Ioi a ×ˢ univ)) = 0
    rw [frontier_prod_univ_eq,frontier_Ioi,Measure.prod_prod,measure_poissonSwitchGaussianLimitLaw_singleton,zero_mul]
  have hPos : 0 < (A:Measure ℝ).real (Ioi a) := measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos a
  have hA : (A:Measure ℝ) (Ioi a) ≠ 0 := fun he ↦ hPos.ne' (by simp [measureReal_def,he])
  have hP : 0 < ((A.prod Q):Measure (ℝ × Y)).real E := by
    change 0 < ((A:Measure ℝ).prod (Q:Measure Y) (Ioi a ×ˢ univ)).toReal
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact hPos
  have hWeak := tendsto_conditionedObservationLaw_of_weak_of_null_frontier P (A.prod Q) h hE hNull hP continuous_snd
  have hTarget := conditionedObservationLaw_prod_snd_of_ne_zero A Q measurableSet_Ioi hA
  rw [hTarget] at hWeak
  refine hWeak.congr fun n ↦ ?_
  let U (p : Ω n) := (X n p,F n p)
  have hU : MeasurePreserving U (μ n) (P n:Measure (ℝ × Y)) :=
    ⟨(hX n).prodMk (hF n),rfl⟩
  have hPre : U ⁻¹' E = {p | a < X n p} := by ext p; simp [U,E]
  have hEq := (conditionedObservationLaw_comp_of_measurePreserving hU measurable_snd hE).symm
  rwa [hPre] at hEq

namespace PlanarPoissonSample

theorem tendsto_conditioned_poissonSwitchEnergy_given_endpoint_gt (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw law (measurable_poissonCountNormalizedSwitchProfileEnergy n)
      {p | a < poissonSwitchEndpointFluctuation n p}) atTop (𝓝 poissonCountNormalizedSwitchBridgeEnergyLimitLaw) :=
  tendsto_conditionedObservationLaw_of_gaussian_joint_limit (fun _ ↦ law)
    measurable_poissonSwitchEndpointFluctuation measurable_poissonCountNormalizedSwitchProfileEnergy
    tendsto_poissonSwitchEndpointEnergyLaw a

theorem tendsto_conditioned_poissonSwitchBridge_given_endpoint_gt (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw law (measurable_poissonCountNormalizedSwitchBridgePath n)
      {p | a < poissonSwitchEndpointFluctuation n p}) atTop (𝓝 poissonCountNormalizedSwitchBridgePathLimitLaw) :=
  tendsto_conditionedObservationLaw_of_gaussian_joint_limit (fun _ ↦ law)
    measurable_poissonSwitchEndpointFluctuation measurable_poissonCountNormalizedSwitchBridgePath
    tendsto_poissonSwitchEndpointCountNormalizedBridgeLaw a

end PlanarPoissonSample

theorem tendsto_conditioned_bandSwitchEnergy_given_endpoint_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v w : Bool) (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
      ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n)))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}) atTop
      (𝓝 poissonCountNormalizedSwitchBridgeEnergyLimitLaw) := by
  exact tendsto_conditionedObservationLaw_of_gaussian_joint_limit
    (fun n ↦ matrixLaw (W n) (L n))
    (fun n ↦ (measurable_pi_apply v).comp (measurable_bandJointSwitchEndpointFluctuation (s n) (z n) (r n)))
    (fun n ↦ (measurable_pi_apply w).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n)))
    (tendsto_bandSwitchEndpointEnergy_pairLaw W L r s z hLaw v w) a

end NHBandPoisson
