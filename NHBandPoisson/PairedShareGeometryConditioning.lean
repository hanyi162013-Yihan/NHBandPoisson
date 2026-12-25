module

public import NHBandPoisson.PairedShareOverlapKernelLimit
public import NHBandPoisson.GeometryPreservingObservationConditioning

/-! Conditioning on an event of the observed geometry commutes with
the Gaussian-square readout of a joint overlap law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem gaussianPairedShareWithGeometryLaw_fst (Q : ProbabilityMeasure (X × ℝ)) :
    (gaussianPairedShareWithGeometryLaw Q).map Prod.fst = Q.map Prod.fst :=
  observationLaw_prod_map_fst_of_geometry (circularGaussianPair (1 / 2))
    continuous_gaussianPairedShareWithGeometry.measurable rfl Q

theorem conditioned_gaussianPairedShareWithGeometryLaw
    (Q : ProbabilityMeasure (X × ℝ)) {E : Set X} (hE : MeasurableSet E)
    (hPos : (Q : Measure (X × ℝ)) (Prod.fst ⁻¹' E) ≠ 0) :
    conditionedObservationLaw (gaussianPairedShareWithGeometryLaw Q : Measure (X × (ℝ × ℝ)))
        measurable_id (Prod.fst ⁻¹' E) =
      gaussianPairedShareWithGeometryLaw (conditionedObservationLaw (Q : Measure (X × ℝ)) measurable_id (Prod.fst ⁻¹' E)) :=
  conditionedObservationLaw_prod_of_geometry (circularGaussianPair (1 / 2))
    continuous_gaussianPairedShareWithGeometry.measurable rfl Q hE hPos

set_option maxHeartbeats 2500000 in
theorem tendsto_conditionedPairedShareObservationLaw_of_geometry
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} {p : ∀ n, Ω n → ℝ × ℝ}
    (hg : ∀ n, Measurable (g n)) (hp : ∀ n, Measurable (p n))
    {Q : ProbabilityMeasure (X × ℝ)}
    (hWeak : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (hp n))) atTop
      (𝓝 (gaussianPairedShareWithGeometryLaw Q)))
    {E : Set X} (hE : IsClopen E) (hPos : 0 < (Q : Measure (X × ℝ)).real (Prod.fst ⁻¹' E)) :
    Tendsto (fun n ↦ conditionedObservationLaw (μ n) ((hg n).prodMk (hp n)) (g n ⁻¹' E)) atTop
      (𝓝 (gaussianPairedShareWithGeometryLaw
        (conditionedObservationLaw (Q : Measure (X × ℝ)) measurable_id (Prod.fst ⁻¹' E)))) :=
  tendsto_conditionedObservationLaw_of_geometry (circularGaussianPair (1 / 2))
    continuous_gaussianPairedShareWithGeometry.measurable rfl μ hg hp hWeak hE hPos

end NHBandPoisson
