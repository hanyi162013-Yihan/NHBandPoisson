module

public import NHBandPoisson.PairedGaussianSquareLaplace
public import NHBandPoisson.PairedShareFamilyOverlapLimit
public import NHBandPoisson.GeometryPreservingObservationConditioning

/-! Conditional independent Gaussian-square pair kernels yield
explicit products of Laplace factors under arbitrary geometry tests. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped BoundedContinuousFunction Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X]

def geometryPairedShareFamilyLaplaceTest
    (G : X →ᵇ ℝ) {s t : I → ℝ} (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, 0 ≤ t j) :
    (X × (I → ℝ × ℝ)) →ᵇ ℝ :=
  G.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    ∏ j, (pairedShareLaplaceTest (hs j) (ht j)).compContinuous
      ⟨fun p ↦ p.2 j, (continuous_apply j).comp continuous_snd⟩

theorem geometryPairedShareFamilyLaplaceTest_apply
    (G : X →ᵇ ℝ) {s t : I → ℝ} (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, 0 ≤ t j)
    (p : X × (I → ℝ × ℝ)) :
    geometryPairedShareFamilyLaplaceTest G hs ht p =
      G p.1 * ∏ j, pairedShareLaplaceTest (hs j) (ht j) (p.2 j) := by
  simp [geometryPairedShareFamilyLaplaceTest]

set_option maxHeartbeats 2500000 in
theorem integral_geometryPairedShareFamilyLaplaceTest
    (Q : ProbabilityMeasure (X × (I → ℝ)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × (I → ℝ))), ∀ j, q.2 j ∈ Icc (0 : ℝ) 1)
    (G : X →ᵇ ℝ) {s t : I → ℝ} (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, 0 ≤ t j) :
    (∫ p, geometryPairedShareFamilyLaplaceTest G hs ht p ∂
      (gaussianPairedShareFamilyWithGeometryLaw Q : Measure (X × (I → ℝ × ℝ)))) =
      ∫ q, G q.1 * ∏ j, pairedGaussianLaplaceFactor (q.2 j) (s j) (t j) ∂(Q : Measure (X × (I → ℝ))) := by
  let κ := Measure.pi (fun _ : I ↦ circularGaussianPair (1 / 2))
  let μ : Measure (X × (I → ℝ)) := Q
  let F := gaussianPairedFamilyWithGeometry (I := I) (X := X)
  let L := geometryPairedShareFamilyLaplaceTest G hs ht
  have hF : Measurable F := continuous_gaussianPairedFamilyWithGeometry.measurable
  have hI : Integrable (L ∘ F) (μ.prod κ) :=
    Integrable.of_bound (L.continuous.measurable.comp hF).aestronglyMeasurable ‖L‖
      (ae_of_all _ fun x ↦ L.norm_coe_le_norm (F x))
  change (∫ p, L p ∂(μ.prod κ).map F) = _
  rw [integral_map hF.aemeasurable L.continuous.aestronglyMeasurable]
  change (∫ p, (L ∘ F) p ∂μ.prod κ) = _
  rw [integral_prod (L ∘ F) hI]
  apply integral_congr_ae
  filter_upwards [hQ] with q hq
  let f (j : I) (z : ℂ × ℂ) := pairedShareLaplaceTest (hs j) (ht j) (gaussianPairSquaredOverlapProjection (q.2 j) z)
  have hRead (z : I → ℂ × ℂ) : L (F (q, z)) = G q.1 * ∏ j, f j (z j) :=
    geometryPairedShareFamilyLaplaceTest_apply G hs ht (F (q, z))
  simp_rw [Function.comp_apply, hRead, integral_const_mul]
  change G q.1 * (∫ z, ∏ j, f j (z j) ∂κ) = _
  rw [integral_fintype_prod_eq_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact integral_circularGaussianPair_pairedShareLaplaceTest (hq j) (hs j) (ht j)

set_option maxHeartbeats 1900000 in
theorem tendsto_geometryPairedShareFamilyLaplaceTest_of_weak
    (P : ℕ → ProbabilityMeasure (X × (I → ℝ × ℝ))) (Q : ProbabilityMeasure (X × (I → ℝ)))
    (hWeak : Tendsto P atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw Q)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × (I → ℝ))), ∀ j, q.2 j ∈ Icc (0 : ℝ) 1)
    (G : X →ᵇ ℝ) {s t : I → ℝ} (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, 0 ≤ t j) :
    Tendsto (fun n ↦ ∫ p, geometryPairedShareFamilyLaplaceTest G hs ht p ∂(P n : Measure (X × (I → ℝ × ℝ))))
      atTop (𝓝 (∫ q, G q.1 * ∏ j, pairedGaussianLaplaceFactor (q.2 j) (s j) (t j) ∂(Q : Measure (X × (I → ℝ))))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak (geometryPairedShareFamilyLaplaceTest G hs ht)
  rwa [integral_geometryPairedShareFamilyLaplaceTest Q hQ G hs ht] at h

theorem tendsto_geometryPairedShareFamilyLaplaceTest_of_conditioned_weak
    (P : ℕ → ProbabilityMeasure (X × (I → ℝ × ℝ))) (Q : ProbabilityMeasure (X × (I → ℝ)))
    (D : Set (X × (I → ℝ)))
    (hWeak : Tendsto P atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw
      (conditionedObservationLaw (Q : Measure (X × (I → ℝ))) measurable_id D))))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × (I → ℝ))), ∀ j, q.2 j ∈ Icc (0 : ℝ) 1)
    (G : X →ᵇ ℝ) {s t : I → ℝ} (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, 0 ≤ t j) :
    Tendsto (fun n ↦ ∫ p, geometryPairedShareFamilyLaplaceTest G hs ht p ∂(P n : Measure (X × (I → ℝ × ℝ))))
      atTop (𝓝 (∫ q, G q.1 * ∏ j, pairedGaussianLaplaceFactor (q.2 j) (s j) (t j) ∂
        (conditionedObservationLaw (Q : Measure (X × (I → ℝ))) measurable_id D : Measure (X × (I → ℝ))))) := by
  apply tendsto_geometryPairedShareFamilyLaplaceTest_of_weak P _ hWeak _ G hs ht
  by_cases hD : (Q : Measure (X × (I → ℝ))) D = 0
  · simpa [conditionedObservationLaw, hD, observationLaw, Measure.map_id] using hQ
  · rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hD, Measure.map_id]
    exact cond_absolutelyContinuous.ae_le hQ

end NHBandPoisson
