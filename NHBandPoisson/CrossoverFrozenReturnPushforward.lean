module

public import NHBandPoisson.CrossoverFrozenReturnMoments

/-! Adding any measurable row observable to the frozen field
preserves the second moment of its return factor. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

set_option maxHeartbeats 4100000 in
theorem integrable_and_integral_square_crossoverFrozenReturn_pushforward
    {k l : ℕ} {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : ProbabilityMeasure (GinibreTangentFrozenComponent k→RingIncrements (l+1)))
    (ν : ProbabilityMeasure Z) (q W : ℝ)
    (T : (GinibreTangentFrozenComponent k→RingIncrements (l+1))×Z→Y) (hT : Measurable T) :
    let X := GinibreTangentFrozenComponent k→RingIncrements (l+1)
    let R (f : X) := ginibreRowConstraintDensityRatio
      (ginibreCyclicComplexRowCovariance l q W) (ginibreTangentFrozenClosingWeight f)
    let P := (μ.prod ν).map (fun p ↦ (T p,R p.1))
    (Integrable (fun p : Y×ℝ ↦ p.2^2) (P:Measure (Y×ℝ)) ↔
      Integrable (fun f : X ↦ (R f)^2) (μ:Measure X)) ∧
    (∫ p : Y×ℝ,p.2^2 ∂(P:Measure (Y×ℝ)))=∫ f : X,(R f)^2 ∂(μ:Measure X) := by
  intro X R P
  have hM : Measurable (fun p : Y×ℝ ↦ p.2^2) := measurable_snd.pow_const 2
  have hR : Measurable R := measurable_ginibreActualFrozenShear_returnRatio q W
  have hMap : Measurable (fun p : X×Z ↦ (T p,R p.1)) := hT.prodMk (hR.comp measurable_fst)
  have hF : MeasurePreserving (Prod.fst:X×Z→X) ((μ:Measure X).prod (ν:Measure Z)) (μ:Measure X) :=
    measurePreserving_fst
  constructor
  · change Integrable (fun p : Y×ℝ ↦ p.2^2)
      (((μ:Measure X).prod (ν:Measure Z)).map (fun p ↦ (T p,R p.1))) ↔ _
    rw [integrable_map_measure hM.aestronglyMeasurable hMap.aemeasurable]
    exact hF.integrable_comp (hR.pow_const 2).aestronglyMeasurable
  · change (∫ p : Y×ℝ,p.2^2 ∂(((μ:Measure X).prod (ν:Measure Z)).map (fun p ↦ (T p,R p.1))))=_
    rw [integral_map hMap.aemeasurable hM.aestronglyMeasurable]
    have he := integral_map (μ:=(μ:Measure X).prod (ν:Measure Z))
      hF.measurable.aemeasurable (hR.pow_const 2).aestronglyMeasurable
    rw [hF.map_eq] at he
    exact he.symm

end NHBandPoisson
