module

public import NHBandPoisson.PoissonMovingTraceEventLimit
public import NHBandPoisson.PoissonTraceCenteredObservables

/-! Count variation and full-sequence vague couplings for the actual
periodic and open matrices under moving trace conditioning. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def PoissonSpectrumObservables {W L : ℕ → ℕ}
    (μ : ∀ n, Measure (BandMatrix (W n) (L n))) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  (∀ (q : ℕ) (B : Fin q → Set ℂ), (∀ i, IsCompact (B i)) → (∀ i, volume (frontier (B i)) = 0) →
    TendstoUniformly (fun n S ↦ (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B).real S)
      (fun S ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real S) atTop) ∧
  ∃ P : Measure ((PlanarPoissonSample.State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
    P.map (fun p ↦ p.1.1) = PlanarPoissonSample.law ∧
    (∀ n, P.map (fun p ↦ p.2 n) = μ n) ∧
    ∀ᵐ p ∂P, Tendsto (fun n ↦ scaledSpectralConfiguration (s n) (z n) (p.2 n))
      atTop (𝓝 (PlanarPoissonSample.configuration p.1.1))

theorem poissonSpectrumObservables_of_weak {W L : ℕ → ℕ}
    (μ : ∀ n, Measure (BandMatrix (W n) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ℕ → ℝ) (z : ℕ → ℂ)
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw)) :
    PoissonSpectrumObservables μ s z := by
  refine ⟨fun _ _ ↦ tendstoUniformly_compactPoissonWindowCountVectorLaw μ s z h,?_⟩
  exact exists_fullSequenceObservationCoupling_of_pseudometrizable μ
    PlanarPoissonSample.law (fun n ↦ scaledSpectralConfiguration (s n) (z n))
    (fun n ↦ measurable_scaledSpectralConfiguration (s n) (z n))
    PlanarPoissonSample.configuration PlanarPoissonSample.continuous_configuration.measurable h

theorem matrixMeanTrace_event_mass_of_trace_disintegration {W L : ℕ}
    (μ M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (γ : Measure ℂ) [IsProbabilityMeasure γ]
    (hDec : μ.map (fun A ↦ (matrixMeanTrace A,A)) = γ ⊗ₘ traceConditionedMatrixKernel M)
    {E : Set ℂ} (hE : MeasurableSet E) : μ (matrixMeanTrace ⁻¹' E) = γ E := by
  have hT : Measurable (fun A : BandMatrix W L ↦ (matrixMeanTrace A,A)) :=
    (continuous_matrixMeanTrace W L).measurable.prodMk measurable_id
  calc
    μ (matrixMeanTrace ⁻¹' E) = (μ.map (fun A ↦ (matrixMeanTrace A,A))) (Prod.fst ⁻¹' E) :=
      (Measure.map_apply hT (measurable_fst hE)).symm
    _ = γ E := by
      rw [hDec,← Measure.map_apply measurable_fst hE]
      exact congrArg (fun m : Measure ℂ ↦ m E) (Measure.fst_compProd γ _)

theorem scaledBandSpectralPointProcessLaw_cond_eq_conditionedObservationLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) (E : Set (BandMatrix W L)) (hE : μ E ≠ 0) :
    let _ := cond_isProbabilityMeasure hE
    scaledBandSpectralPointProcessLaw (cond μ E) s z =
      conditionedObservationLaw μ (measurable_scaledSpectralConfiguration s z) E := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hE]
  rfl

def BulkMovingTraceEventPoissonObservables : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ R : ℕ → ℝ, (∀ n, 1 ≤ R n) →
    Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ) (E : ℕ → Set ℂ), (∀ n, z n ∈ bulk δ) →
    (∀ n, MeasurableSet (E n)) →
    (∀ n, circularGaussian (traceShiftVariance (W n) (L n)) (E n) ≠ 0) →
    (∀ n, ∀ t ∈ E n, (z n,t) ∈ PrescribedTraceDomain (W n) (L n) δ (R n)) →
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    PoissonSpectrumObservables (fun n ↦ cond (matrixLaw (W n) (L n)) (matrixMeanTrace ⁻¹' E n)) s z ∧
    PoissonSpectrumObservables (fun n ↦ cond (openMatrixLaw (W n) (L n)) (matrixMeanTrace ⁻¹' E n)) s z

set_option maxHeartbeats 4000000 in
theorem bulkMovingTraceEventPoissonObservables_of_pointProcess
    (h : BulkMovingTraceEventPoissonLimit) : BulkMovingTraceEventPoissonObservables := by
  intro δ hδ hδ' W L hW hL hN hScale R hR hGrowth z E hz hE hMass hWindow
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  have hL' (n : ℕ) : 0 < L n := by have := hL n; omega
  obtain ⟨hRing,hOpen⟩ := h δ hδ hδ' W L hW hL hN hScale R hR hGrowth z E hz hE hMass hWindow
  have hRingMass (n : ℕ) : (matrixLaw (W n) (L n)) (matrixMeanTrace ⁻¹' E n) ≠ 0 :=
    (matrixMeanTrace_event_mass_of_trace_disintegration _ _ _
      (matrixLaw_map_trace_eq_compProd (hW n) (hL' n)) (hE n)).trans_ne (hMass n)
  have hOpenMass (n : ℕ) : (openMatrixLaw (W n) (L n)) (matrixMeanTrace ⁻¹' E n) ≠ 0 :=
    (matrixMeanTrace_event_mass_of_trace_disintegration _ _ _
      (openMatrixLaw_map_trace_eq_compProd (hW n) (hL' n)) (hE n)).trans_ne (hMass n)
  let _ : ∀ n, IsProbabilityMeasure (cond (matrixLaw (W n) (L n)) (matrixMeanTrace ⁻¹' E n)) :=
    fun n ↦ cond_isProbabilityMeasure (hRingMass n)
  let _ : ∀ n, IsProbabilityMeasure (cond (openMatrixLaw (W n) (L n)) (matrixMeanTrace ⁻¹' E n)) :=
    fun n ↦ cond_isProbabilityMeasure (hOpenMass n)
  exact ⟨poissonSpectrumObservables_of_weak _ s z (hRing.congr fun n ↦
      (scaledBandSpectralPointProcessLaw_cond_eq_conditionedObservationLaw _ (s n) (z n)
        _ (hRingMass n)).symm),
    poissonSpectrumObservables_of_weak _ s z (hOpen.congr fun n ↦
      (scaledBandSpectralPointProcessLaw_cond_eq_conditionedObservationLaw _ (s n) (z n)
        _ (hOpenMass n)).symm)⟩

end NHBandPoisson
