module

public import NHBandPoisson.BulkPoissonTraceCoupling

/-! Both coordinates of the coupled spectral limit are unit Poisson,
and each is independent of the standard circular Gaussian trace. -/

@[expose] public noncomputable section

open Function MeasureTheory

namespace NHBandPoisson

theorem poissonTraceCoupledLimitLaw_map_trace_original (r : ℝ) :
    (poissonTraceCoupledLimitLaw r).map (fun p ↦ (p.1,p.2.1)) =
      (circularGaussianProbability 1).prod unitPlanarPoissonLaw := by
  let T := traceCenteredSpectrumReadout r
  let F (p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure) := (p.1,p.2.1)
  have hT : Continuous T := continuous_traceCenteredSpectrumReadout.comp
    (continuous_const.prodMk continuous_id)
  have hF : Measurable F := measurable_fst.prodMk measurable_snd.fst
  apply ProbabilityMeasure.toMeasure_injective
  change (((circularGaussian 1).prod (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)).map T).map F = _
  rw [Measure.map_map hF hT.measurable, show F ∘ T = id from rfl, Measure.map_id]
  rfl

theorem poissonTraceCoupledLimitLaw_map_trace_centered (r : ℝ) :
    (poissonTraceCoupledLimitLaw r).map (fun p ↦ (p.1,p.2.2)) =
      (circularGaussianProbability 1).prod unitPlanarPoissonLaw := by
  let T := traceCenteredSpectrumReadout r
  let F (p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure) := (p.1,p.2.2)
  have hT : Continuous T := continuous_traceCenteredSpectrumReadout.comp
    (continuous_const.prodMk continuous_id)
  have hF : Measurable F := measurable_fst.prodMk measurable_snd.snd
  apply ProbabilityMeasure.toMeasure_injective
  change (((circularGaussian 1).prod (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)).map T).map F = _
  rw [Measure.map_map hF hT.measurable]
  have hComp : F ∘ T = fun p ↦ (p.1,PlanarVagueMeasure.translate (-(((-r:ℝ):ℂ)*p.1)) p.2) := by
    funext p
    simp [F,T,traceCenteredSpectrumReadout]
  rw [hComp]
  exact congrArg (fun P : ProbabilityMeasure (ℂ × PlanarVagueMeasure) ↦ (P : Measure (ℂ × PlanarVagueMeasure)))
    (gaussianTraceTranslatedPlanarLaw_unitPlanarPoissonLaw (-r))

theorem poissonTraceCoupledLimitLaw_map_original (r : ℝ) :
    (poissonTraceCoupledLimitLaw r).map (fun p ↦ p.2.1) = unitPlanarPoissonLaw := by
  have h := congrArg (fun P : ProbabilityMeasure (ℂ × PlanarVagueMeasure) ↦ P.map Prod.snd)
    (poissonTraceCoupledLimitLaw_map_trace_original r)
  rw [ProbabilityMeasure.map_snd_prod] at h
  apply ProbabilityMeasure.toMeasure_injective
  have he := congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P : Measure PlanarVagueMeasure)) h
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_snd (measurable_fst.prodMk measurable_snd.fst)] at he
  exact he

theorem poissonTraceCoupledLimitLaw_map_centered (r : ℝ) :
    (poissonTraceCoupledLimitLaw r).map (fun p ↦ p.2.2) = unitPlanarPoissonLaw := by
  have h := congrArg (fun P : ProbabilityMeasure (ℂ × PlanarVagueMeasure) ↦ P.map Prod.snd)
    (poissonTraceCoupledLimitLaw_map_trace_centered r)
  rw [ProbabilityMeasure.map_snd_prod] at h
  apply ProbabilityMeasure.toMeasure_injective
  have he := congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P : Measure PlanarVagueMeasure)) h
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_snd (measurable_fst.prodMk measurable_snd.snd)] at he
  exact he

end NHBandPoisson

