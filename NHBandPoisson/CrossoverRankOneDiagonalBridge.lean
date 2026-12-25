module

public import NHBandPoisson.CrossoverRankOneQuadraticStateLimit

/-! The rank-one log diagonal is Brownian bridge run at one quarter
of the variance of its Hermitian tangent coordinate. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem map_crossoverBrownianBridgePathLaw_half (T : ℝ) :
    (crossoverBrownianBridgePathLaw T).map (fun p : P ↦ (1/2:ℝ) • p)=
      crossoverBrownianBridgePathLaw (T/4) := by
  let f (c : ℝ) (p : P) := c • p
  have hf (c : ℝ) : Measurable (f c) := by
    change Measurable (c • (id:P→P))
    exact (continuous_id.const_smul c).measurable
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverBrownianBridgePathLaw
  simp only [ProbabilityMeasure.toMeasure_map]
  change ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one:Measure P).map (f (Real.sqrt (2*T/3)))).map
    (f (1/2))=(quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one:Measure P).map (f (Real.sqrt (2*(T/4)/3)))
  rw [Measure.map_map (hf _) (hf _)]
  congr 1
  funext p
  change (1/2:ℝ) • (Real.sqrt (2*T/3) • p)=_
  rw [smul_smul]
  have h : (1/2:ℝ)*Real.sqrt (2*T/3)=Real.sqrt (2*(T/4)/3) := by
    rw [show 2*(T/4)/3=((1/2:ℝ)^2)*(2*T/3) by ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num : (0:ℝ)≤1/2)]
  rw [h]

theorem map_crossoverHermitianComponentBridgeLaw_rankOne_log (T : ℝ) :
    (crossoverHermitianComponentBridgeLaw 1 T).map
      (fun p : GinibreHermitianComponent 1→P ↦ (1/2:ℝ) • p (.inl 0))=
        crossoverBrownianBridgePathLaw (T/4) := by
  let e : (GinibreHermitianComponent 1→P)→P := Function.eval (.inl 0)
  let F (p : P) := (1/2:ℝ) • p
  have he : Measurable e := measurable_pi_apply _
  have hF : Measurable F := by
    change Measurable ((1/2:ℝ) • (id:P→P))
    exact (continuous_id.const_smul (1/2:ℝ)).measurable
  have h : (crossoverHermitianComponentBridgeLaw 1 T).map e=crossoverBrownianBridgePathLaw T := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact (measurePreserving_eval (fun _ : GinibreHermitianComponent 1 ↦
      (crossoverBrownianBridgePathLaw T:Measure P)) (.inl 0)).map_eq
  change (crossoverHermitianComponentBridgeLaw 1 T).map (F ∘ e)=_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,← Measure.map_map hF he,← ProbabilityMeasure.toMeasure_map,
    h,← ProbabilityMeasure.toMeasure_map,map_crossoverBrownianBridgePathLaw_half T]

end NHBandPoisson
