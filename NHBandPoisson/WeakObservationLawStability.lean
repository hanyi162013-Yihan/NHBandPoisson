module

public import NHBandPoisson.IndependentEmpiricalWeakLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Almost-sure convergence gives weak convergence of the observed laws.
Continuous images preserve inner regularity on open sets. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_observationLaw_of_ae_tendsto
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : ℕ → Ω → X} {Z : Ω → X}
    (hY : ∀ n,Measurable (Y n)) (hZ : Measurable Z)
    (h : ∀ᵐ ω ∂μ,Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) :
    Tendsto (fun n ↦ observationLaw μ (hY n)) atTop (𝓝 (observationLaw μ hZ)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hYMap n : (∫ x,f x ∂observationLaw μ (hY n))=∫ ω,f (Y n ω) ∂μ :=
    integral_map (hY n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  have hZMap : (∫ x,f x ∂observationLaw μ hZ)=∫ ω,f (Z ω) ∂μ :=
    integral_map hZ.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [hYMap,hZMap]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (hY n)).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm (Y n ω))
  exact h.mono fun ω hω ↦ (f.continuous.tendsto (Z ω)).comp hω

theorem innerRegular_probabilityMeasure_map_continuous
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ProbabilityMeasure X) {F : X → Y} (hF : Continuous F)
    (hP : (P : Measure X).InnerRegularWRT IsCompact IsOpen) :
    ((P.map F : ProbabilityMeasure Y) : Measure Y).InnerRegularWRT IsCompact IsOpen := by
  intro U hU r hr
  change r<((P:Measure X).map F) U at hr
  rw [Measure.map_apply hF.measurable hU.measurableSet] at hr
  obtain ⟨K,hKU,hK,hrK⟩ := hP (hU.preimage hF) r hr
  have hFK : IsCompact (F '' K) := hK.image hF
  refine ⟨F '' K,Set.image_subset_iff.mpr hKU,hFK,?_⟩
  change _<((P : Measure X).map F) (F '' K)
  rw [Measure.map_apply hF.measurable hFK.isClosed.measurableSet]
  exact hrK.trans_le (measure_mono (Set.subset_preimage_image _ _))

end NHBandPoisson
