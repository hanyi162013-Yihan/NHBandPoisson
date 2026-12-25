module

public import NHBandPoisson.BulkGrowingSwitchEndpointEnergyLimit
public import NHBandPoisson.SwitchProfileEnergyTailLimit

/-! Joint threshold events for count fluctuation and discrepancy
converge to the products of their marginal probabilities. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_measureReal_prod_Ioi_of_tendsto_of_singletons_null {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (ℝ × ℝ)} {Q R : ProbabilityMeasure ℝ}
    (h : Tendsto P l (𝓝 (Q.prod R))) {a b : ℝ}
    (ha : (Q:Measure ℝ) {a} = 0) (hb : (R:Measure ℝ) {b} = 0) :
    Tendsto (fun i ↦ (P i:Measure (ℝ × ℝ)).real (Ioi a ×ˢ Ioi b)) l
      (𝓝 ((Q:Measure ℝ).real (Ioi a)*(R:Measure ℝ).real (Ioi b))) := by
  let M := (Q:Measure ℝ).prod (R:Measure ℝ)
  have hNull : M (frontier (Ioi a ×ˢ Ioi b)) = 0 := by
    rw [frontier_prod_eq,frontier_Ioi,frontier_Ioi]
    apply measure_union_null
    · simp [M,Measure.prod_prod,hb]
    · simp [M,Measure.prod_prod,ha]
  have h' := (ENNReal.tendsto_toReal (measure_ne_top M (Ioi a ×ˢ Ioi b))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hNull)
  change Tendsto _ l (𝓝 ((M (Ioi a ×ˢ Ioi b)).toReal)) at h'
  simpa only [M,Measure.prod_prod,ENNReal.toReal_mul,measureReal_def,Function.comp_def] using h'

open PlanarPoissonSample

namespace PlanarPoissonSample

theorem measure_poissonSwitchGaussianLimitLaw_singleton (a : ℝ) :
    (poissonSwitchGaussianLimitLaw:Measure ℝ) {a} = 0 := by
  have hV : poissonSwitchVarianceRate.toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr poissonSwitchVarianceRate_pos).ne'
  have : NullSingletonClass (gaussianReal 0 poissonSwitchVarianceRate.toNNReal) :=
    nullSingletonClass_gaussianReal hV
  change gaussianReal 0 poissonSwitchVarianceRate.toNNReal {a} = 0
  exact measure_singleton a

theorem tendsto_measureReal_poissonSwitchEndpointEnergy_gt (a b : ℝ) :
    Tendsto (fun n ↦ law.real {p | a < poissonSwitchEndpointFluctuation n p ∧
      b < poissonCountNormalizedSwitchProfileEnergy n p}) atTop
      (𝓝 ((poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a)*
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi b))) := by
  refine (tendsto_measureReal_prod_Ioi_of_tendsto_of_singletons_null tendsto_poissonSwitchEndpointEnergyLaw
    (measure_poissonSwitchGaussianLimitLaw_singleton a)
    (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton b)).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal (Measure.map_apply
    ((measurable_poissonSwitchEndpointFluctuation n).prodMk (measurable_poissonCountNormalizedSwitchProfileEnergy n))
    (measurableSet_Ioi.prod measurableSet_Ioi))

end PlanarPoissonSample

theorem poissonDiagonalSwitchEndpointEnergyLimitLaw_eval (v w : Bool) :
    poissonDiagonalSwitchEndpointEnergyLimitLaw.map (fun x ↦ (x.1 v,x.2 w)) =
      poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let M := ((poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw):Measure (ℝ × ℝ))
  let J (x : ℝ × ℝ) := ((fun _ : Bool ↦ x.1),fun _ : Bool ↦ x.2)
  let E (x : (Bool → ℝ) × (Bool → ℝ)) := (x.1 v,x.2 w)
  have hJ : Continuous J := (continuous_pi fun _ ↦ continuous_fst).prodMk (continuous_pi fun _ ↦ continuous_snd)
  have hE : Continuous E := ((continuous_apply v).comp continuous_fst).prodMk ((continuous_apply w).comp continuous_snd)
  change (M.map J).map E = M
  rw [Measure.map_map hE.measurable hJ.measurable,show E ∘ J = id from rfl,Measure.map_id]

theorem tendsto_bandSwitchEndpointEnergy_pairLaw
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v w : Bool) :
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
      (((measurable_pi_apply v).comp (measurable_bandJointSwitchEndpointFluctuation (s n) (z n) (r n))).prodMk
        ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n)))))
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw)) := by
  let E (x : (Bool → ℝ) × (Bool → ℝ)) := (x.1 v,x.2 w)
  have hE : Continuous E := ((continuous_apply v).comp continuous_fst).prodMk ((continuous_apply w).comp continuous_snd)
  have h := (ProbabilityMeasure.continuous_map hE).continuousAt.tendsto.comp hLaw
  rw [show poissonDiagonalSwitchEndpointEnergyLimitLaw.map E =
    poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw from
    poissonDiagonalSwitchEndpointEnergyLimitLaw_eval v w] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let Y (A : BandMatrix (W n) (L n)) :=
    (bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A,
      bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A)
  let M := matrixLaw (W n) (L n)
  have hY : Measurable Y := (measurable_bandJointSwitchEndpointFluctuation _ _ _).prodMk
    (measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _)
  change (M.map Y).map E = M.map (E ∘ Y)
  rw [Measure.map_map hE.measurable hY]

theorem tendsto_measureReal_bandSwitchEndpointEnergy_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (v w : Bool) (a b : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
      a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v ∧
      b < bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A w}) atTop
      (𝓝 ((poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a)*
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi b))) := by
  have h := tendsto_bandSwitchEndpointEnergy_pairLaw W L r s z hLaw v w
  refine (tendsto_measureReal_prod_Ioi_of_tendsto_of_singletons_null h
    (measure_poissonSwitchGaussianLimitLaw_singleton a)
    (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton b)).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal (Measure.map_apply
    (((measurable_pi_apply v).comp (measurable_bandJointSwitchEndpointFluctuation (s n) (z n) (r n))).prodMk
      ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n))))
    (measurableSet_Ioi.prod measurableSet_Ioi))

end NHBandPoisson
