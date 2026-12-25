module

public import NHBandPoisson.CrossoverScalarCubicIndependentBridgeGrid
public import NHBandPoisson.MarkedDyadicPathWeakLimit

/-! The full cubic converges jointly with the independent
Gaussian bridge in the uniform path topology. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 2200000 in
theorem tendsto_crossoverScalarCubic_iidBridgePath_productLaw
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → Icc (0:ℝ) (1-δ)) (q₀ : Icc (0:ℝ) (1-δ)) (hq : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let G := zeroMeanGaussianLaw (crossoverScalarCubicVariance hδ hδ₁ q₀)
    let B := crossoverBrownianBridgePathLaw 1
    Tendsto (fun n ↦ (crossoverGaussianBlockProbability (l n+1)).map (fun x ↦
      (crossoverScalarCubicStatistic (l n+1) (q n:ℝ) x,ringIidGaussianPathSample (l n) x)))
      atTop (𝓝 (G.prod B)) := by
  intro G B
  let L n := l n+1
  let ν n := crossoverGaussianBlockProbability (L n)
  let X (n : ℕ) := crossoverScalarCubicStatistic (L n) (q n:ℝ)
  let Y (n : ℕ) := ringIidGaussianPathSample (l n)
  let F (n : ℕ) (x : Fin (L n) → ℝ) := (X n x,Y n x)
  let Q := G.prod B
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hF (n : ℕ) : Measurable (F n) :=
    ((continuous_crossoverScalarCubicStatistic (L n) (q n:ℝ)).prodMk
      (continuous_ringIidGaussianPathSample (l n))).measurable
  have hC : Tendsto (fun n ↦ (ν n).map (X n)) atTop (𝓝 G) := by
    have h := (tendstoInDistribution_crossoverScalarCubicStatistic_of_varying_bulk hδ hδ₁ q q₀ hq L hL).tendsto
    simp only [Measure.map_id] at h
    change Tendsto _ atTop (𝓝 G) at h
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  have hB : Tendsto (fun n ↦ (ν n).map (Y n)) atTop (𝓝 B) := tendsto_crossoverIidGaussianBridgePathLaw l hl
  change Tendsto (fun n ↦ (ν n).map (F n)) atTop (𝓝 Q)
  apply tendsto_markedPathLaw_of_marginals_and_dyadic
  · change Tendsto _ atTop (𝓝 ((G.prod B).map Prod.fst))
    rw [ProbabilityMeasure.map_fst_prod]
    refine hC.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map measurable_fst (hF n)).symm
  · change Tendsto _ atTop (𝓝 ((G.prod B).map Prod.snd))
    rw [ProbabilityMeasure.map_snd_prod]
    refine hB.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map measurable_snd (hF n)).symm
  · intro d
    let t := unitDyadicGrid d
    have hStrict : StrictMono t := by
      intro i j hij
      change ((i.val:ℝ)/(2:ℝ)^d)<((j.val:ℝ)/(2:ℝ)^d)
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
    let E := unitDyadicPathEvalCLM d
    have hE : Measurable E := E.continuous.measurable
    let C := B.map (fun f j ↦ f (t j))
    have hW := tendsto_crossoverScalarCubic_iidBridgeGrid_productLaw t hStrict (unitDyadicGrid_zero d)
      (unitDyadicGrid_last d) hδ hδ₁ q q₀ hq l hl
    have hG : G.map id=G := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
    have he : Q.map (Prod.map id E)=G.prod C := by
      unfold Q C
      rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id hE,hG]
      rfl
    change Tendsto _ atTop (𝓝 (Q.map (Prod.map id E)))
    rw [he]
    refine hW.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map (measurable_id.prodMap hE) (hF n)).symm

end NHBandPoisson
