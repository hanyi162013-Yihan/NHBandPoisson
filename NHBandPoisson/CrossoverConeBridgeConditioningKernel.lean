module

public import NHBandPoisson.CrossoverConePinnedBridgeLaw
public import NHBandPoisson.ProbabilityMeasureContinuousKernel
public import NHBandPoisson.CrossoverPathTerminalPinning

/-! Endpoint conditioning is a mixture of the continuous pinned
Cholesky bridge kernel over the conditioned endpoint coordinates. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverCholeskyEndpointBridgeKernel {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) : Kernel Y[k] X[k+1] :=
  probabilityMeasureKernelOfContinuous _ (continuous_crossoverCholeskyEndpointBridge hT v k)

instance {T : ℝ} (hT : 0<T) (v : ℕ → ℝ) (k : ℕ) :
    IsMarkovKernel (crossoverCholeskyEndpointBridgeKernel hT v k) := by
  unfold crossoverCholeskyEndpointBridgeKernel
  infer_instance

def crossoverCholeskyEndpointMarginal {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) : ProbabilityMeasure Y[k] := by
  let V := crossoverCholeskyEndpointVolume k
  let K := crossoverCholeskyEndpointDensityKernel hT v k
  refine ⟨V.withDensity (fun p ↦ K p univ),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h := congrArg (fun μ : Measure X[k+1] ↦ μ univ)
    (crossoverCholeskyEndpointDensityKernel_integrates hT v k)
  change (V.bind K) univ = _ at h
  rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable,measure_univ] at h
  exact h

theorem crossoverCholeskyEndpointMarginal_apply {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) {s : Set Y[k]} (hs : MeasurableSet s) :
    (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k]) s =
      ∫⁻ p in s, crossoverCholeskyEndpointDensityKernel hT v k p univ
        ∂crossoverCholeskyEndpointVolume k :=
  withDensity_apply _ hs

theorem crossoverCholeskyEndpointMarginal_pos_open {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) {s : Set Y[k]} (hs : IsOpen s) (hN : s.Nonempty) :
    0 < (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k]) s := by
  rw [crossoverCholeskyEndpointMarginal_apply hT v k hs.measurableSet]
  let K := crossoverCholeskyEndpointDensityKernel hT v k
  have hS : Function.support (fun p ↦ K p univ) = univ :=
    eq_univ_of_forall fun p ↦ (crossoverCholeskyEndpointDensityKernel_mass_pos hT v k p).ne'
  rw [setLIntegral_pos_iff (K.measurable_coe MeasurableSet.univ),hS,univ_inter]
  exact hs.measure_pos _ hN

def crossoverCholeskyConeTerminalWindow (k : ℕ) (s : Set Y[k]) : Set X[k+1] :=
  let F := crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyTerminalState (k+1)
  let H := crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k
  F ⁻¹' (H '' s)

theorem measurableSet_crossoverCholeskyConeTerminalWindow (k : ℕ)
    {s : Set Y[k]} (hs : MeasurableSet s) :
    MeasurableSet (crossoverCholeskyConeTerminalWindow k s) :=
  ((continuous_crossoverConeFromCholeskyTerminalState (k+1)).comp
    (continuous_crossoverCholeskyTerminalState (k+1))).measurable
      ((measurableEmbedding_crossoverConeFromCholeskyEndpoints k).measurableSet_image.mpr hs)

set_option maxHeartbeats 1600000 in
theorem restrict_crossoverFreeCholeskyState_eq_endpointBridgeKernel {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) {s : Set Y[k]} (hs : MeasurableSet s) :
    (crossoverFreeCholeskyState hT v k : Measure X[k+1]).restrict
      (crossoverCholeskyConeTerminalWindow k s) =
      crossoverCholeskyEndpointBridgeKernel hT v k ∘ₘ
        (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k]).restrict s := by
  let K := crossoverCholeskyEndpointDensityKernel hT v k
  let B := crossoverCholeskyEndpointBridgeKernel hT v k
  let V := crossoverCholeskyEndpointVolume k
  let d (x : Y[k]) := K x univ
  have hd : Measurable d := K.measurable_coe MeasurableSet.univ
  rw [crossoverCholeskyConeTerminalWindow,restrict_crossoverFreeCholeskyState_coneEndpoint hT v k hs]
  change (V.restrict s).bind K = ((V.withDensity d).restrict s).bind B
  rw [restrict_withDensity hs]
  ext t ht
  rw [Measure.bind_apply ht K.measurable.aemeasurable,Measure.bind_apply ht B.measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd (B.measurable_coe ht)]
  apply lintegral_congr
  intro p
  have hK := crossoverCholeskyEndpointDensityKernel_eq_mass_smul_bridge hT v k p
  change K p = d p • B p at hK
  rw [hK,Measure.smul_apply,smul_eq_mul]
  rfl

theorem measure_crossoverFreeCholeskyState_coneTerminalWindow {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) {s : Set Y[k]} (hs : MeasurableSet s) :
    (crossoverFreeCholeskyState hT v k : Measure X[k+1]) (crossoverCholeskyConeTerminalWindow k s) =
      (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k]) s := by
  have h := congrArg (fun μ : Measure X[k+1] ↦ μ univ)
    (restrict_crossoverFreeCholeskyState_eq_endpointBridgeKernel hT v k hs)
  let B := crossoverCholeskyEndpointBridgeKernel hT v k
  let ν := (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k])
  change ((crossoverFreeCholeskyState hT v k : Measure X[k+1]).restrict
    (crossoverCholeskyConeTerminalWindow k s)) univ = ((ν.restrict s).bind B) univ at h
  rw [Measure.restrict_apply_univ,Measure.bind_apply MeasurableSet.univ B.measurable.aemeasurable] at h
  simpa only [measure_univ,lintegral_const,one_mul,Measure.restrict_apply_univ] using h

theorem crossoverConditionalProbability_coneTerminalWindow {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) {s : Set Y[k]} (hs : MeasurableSet s)
    (hPos : (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k]) s ≠ 0) :
    let h := (measure_crossoverFreeCholeskyState_coneTerminalWindow hT v k hs).symm ▸ hPos
    crossoverConditionalProbability (crossoverFreeCholeskyState hT v k)
      (crossoverCholeskyConeTerminalWindow k s) h =
      probabilityMeasureComposeKernel (crossoverCholeskyEndpointBridgeKernel hT v k)
        (crossoverConditionalProbability (crossoverCholeskyEndpointMarginal hT v k) s hPos) := by
  intro h
  let μ := (crossoverFreeCholeskyState hT v k : Measure X[k+1])
  let ν := (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k])
  let B := crossoverCholeskyEndpointBridgeKernel hT v k
  let E := crossoverCholeskyConeTerminalWindow k s
  apply ProbabilityMeasure.toMeasure_injective
  change (μ E)⁻¹ • μ.restrict E = (((ν s)⁻¹ • ν.restrict s).bind B)
  have hM : μ E = ν s := measure_crossoverFreeCholeskyState_coneTerminalWindow hT v k hs
  have hE : μ.restrict E = (ν.restrict s).bind B :=
    restrict_crossoverFreeCholeskyState_eq_endpointBridgeKernel hT v k hs
  rw [hM,hE,Measure.bind_smul _ _ B.measurable.aemeasurable]

end NHBandPoisson
