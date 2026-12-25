module

public import NHBandPoisson.PoissonTraceMixtureLimit
public import NHBandPoisson.ConditionedObservationLaw

/-! Restricting the actual matrix law to a trace event restricts the
mixing measure of the trace kernel. Moving trace events may have
vanishing probability as long as they lie in the admissible window. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

theorem ae_matrixMeanTrace_traceConditionedMatrixKernel {W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (hM : ∀ᵐ A ∂M, matrixMeanTrace A = 0) (t : ℂ) :
    ∀ᵐ A ∂traceConditionedMatrixKernel M t, matrixMeanTrace A = t := by
  rw [traceConditionedMatrixKernel_apply]
  have hS : Measurable (fun A : BandMatrix W L ↦ A+t • (1:BandMatrix W L)) :=
    (continuous_id.add continuous_const).measurable
  rw [ae_map_iff hS.aemeasurable
    (measurableSet_eq_fun (continuous_matrixMeanTrace W L).measurable measurable_const)]
  filter_upwards [hM] with A hA
  rw [matrixMeanTrace_add_smul_one hW hL,hA,zero_add]

theorem cond_compProd_fst_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure X) [IsProbabilityMeasure γ] (K : Kernel X Y) [IsMarkovKernel K]
    {E : Set X} (hE : MeasurableSet E) :
    cond (γ ⊗ₘ K) (Prod.fst ⁻¹' E) = (cond γ E) ⊗ₘ K := by
  have hMass : (γ ⊗ₘ K) (Prod.fst ⁻¹' E) = γ E := by
    rw [← Measure.map_apply measurable_fst hE]
    exact congrArg (fun μ : Measure X ↦ μ E) (Measure.fst_compProd γ K)
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,hMass,Measure.compProd_smul_left]
  congr 1
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,Measure.compProd_apply (hS.inter (measurable_fst hE)),
    Measure.compProd_apply hS,← lintegral_indicator hE]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ E
  · rw [indicator_of_mem ht]
    congr 1
    ext y
    simp [ht]
  · rw [indicator_of_notMem ht]
    rw [show Prod.mk t ⁻¹' (S ∩ Prod.fst ⁻¹' E) = ∅ by ext y; simp [ht],measure_empty]

theorem traceMixtureSpectralPointProcessLaw_eq_conditional {W L : ℕ}
    (μ M : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] [IsProbabilityMeasure M]
    (γ : Measure ℂ) [IsProbabilityMeasure γ]
    (hDec : μ.map (fun A ↦ (matrixMeanTrace A,A)) = γ ⊗ₘ traceConditionedMatrixKernel M)
    (z : ℂ) {E : Set ℂ} (hE : MeasurableSet E) (hMass : γ E ≠ 0) :
    let _ := cond_isProbabilityMeasure hMass
    traceMixtureSpectralPointProcessLaw M (cond γ E) z =
      conditionedObservationLaw μ
        (measurable_scaledSpectralConfiguration (Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)) z)
        (matrixMeanTrace ⁻¹' E) := by
  let _ := cond_isProbabilityMeasure hMass
  let K := traceConditionedMatrixKernel M
  let T (A : BandMatrix W L) := (matrixMeanTrace A,A)
  let S := scaledSpectralConfiguration (W := W) (L := L)
    (Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)) z
  have hT : MeasurePreserving T μ (γ ⊗ₘ K) :=
    ⟨(continuous_matrixMeanTrace W L).measurable.prodMk measurable_id,hDec⟩
  have hS : Measurable S := measurable_scaledSpectralConfiguration _ _
  have hMass' : (γ ⊗ₘ K) (Prod.fst ⁻¹' E) ≠ 0 := by
    rw [← Measure.map_apply measurable_fst hE,
      show (γ ⊗ₘ K).map Prod.fst = γ from Measure.fst_compProd γ K]
    exact hMass
  have hObs := conditionedObservationLaw_comp_of_measurePreserving hT
    (hS.comp measurable_snd) (measurable_fst hE)
  change _ = conditionedObservationLaw μ ((hS.comp measurable_snd).comp hT.measurable)
    (T ⁻¹' (Prod.fst ⁻¹' E))
  rw [hObs]
  apply ProbabilityMeasure.toMeasure_injective
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hMass',cond_compProd_fst_preimage γ K hE]
  rfl

def BulkMovingTraceEventPoissonLimit : Prop :=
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
    Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_scaledSpectralConfiguration (s n) (z n)) (matrixMeanTrace ⁻¹' E n))
      atTop (𝓝 unitPlanarPoissonLaw) ∧
    Tendsto (fun n ↦ conditionedObservationLaw (openMatrixLaw (W n) (L n))
      (measurable_scaledSpectralConfiguration (s n) (z n)) (matrixMeanTrace ⁻¹' E n))
      atTop (𝓝 unitPlanarPoissonLaw)

set_option maxHeartbeats 4000000 in
theorem bulkMovingTraceEventPoissonLimit_of_traceMixtureLimit
    (h : BulkTraceMixturePoissonLimit) : BulkMovingTraceEventPoissonLimit := by
  intro δ hδ hδ' W L hW hL hN hScale R hR hGrowth z E hz hE hMass hWindow
  let γ (n : ℕ) := circularGaussian (traceShiftVariance (W n) (L n))
  let ρ (n : ℕ) : ProbabilityMeasure ℂ := ⟨cond (γ n) (E n),cond_isProbabilityMeasure (hMass n)⟩
  have hL' (n : ℕ) : 0 < L n := by have := hL n; omega
  have hρ (n : ℕ) :
      ∀ᵐ t ∂(ρ n : Measure ℂ), (z n,t) ∈ PrescribedTraceDomain (W n) (L n) δ (R n) :=
    ae_cond_of_forall_mem (hE n) (hWindow n)
  obtain ⟨hRing,hOpen⟩ := h δ hδ hδ' W L hW hL hN hScale R hR hGrowth z ρ hz hρ
  exact ⟨hRing.congr fun n ↦ traceMixtureSpectralPointProcessLaw_eq_conditional _ _ (γ n)
      (matrixLaw_map_trace_eq_compProd (hW n) (hL' n)) (z n) (hE n) (hMass n),
    hOpen.congr fun n ↦ traceMixtureSpectralPointProcessLaw_eq_conditional _ _ (γ n)
      (openMatrixLaw_map_trace_eq_compProd (hW n) (hL' n)) (z n) (hE n) (hMass n)⟩

theorem bulkMovingTraceEventPoissonLimit_of_theorem1_4 (h : Theorem1_4) :
    BulkMovingTraceEventPoissonLimit :=
  bulkMovingTraceEventPoissonLimit_of_traceMixtureLimit
    (bulkTraceMixturePoissonLimit_of_prescribedTraceLimit (bulkPrescribedTracePoissonLimit_of_theorem1_4 h))

end NHBandPoisson
