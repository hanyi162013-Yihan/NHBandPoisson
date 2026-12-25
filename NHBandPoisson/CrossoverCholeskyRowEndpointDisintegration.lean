module

public import NHBandPoisson.CrossoverWeightedCholeskyLimit

/-! The free row and its terminal value have a joint density
disintegration through the same pinned kernel used in the cyclic limit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "Z[" k "]" => (X[k]×P)

theorem crossoverFreeCholeskyRowEndpoint_disintegrates (k : ℕ) (hk : 0<k)
    {T : ℝ} (hT : 0<T) (x : Z[k]) (s : Set (X[k+1]×E[k])) (hs : MeasurableSet s) :
    let A := (T/2) • crossoverBrownianShearIntegratedGram k
      (fun t ↦ crossoverTriangularShearWeight k (x,t))
    ((crossoverFreeCholeskyShearFiber k hT x:Measure V[k]).map
      (fun f ↦ (crossoverQuadraticStateExtend k (x,f),f 1))) s=
      ∫⁻ y,(crossoverPinnedCholeskyRowKernel k hk hT (x,y)) ((fun z ↦ (z,y)) ⁻¹' s)
        ∂((volume:Measure E[k]).withDensity (fun y ↦ ENNReal.ofReal (crossoverShearEndpointDensity A y))) := by
  intro A
  let w (t : unitInterval) := crossoverTriangularShearWeight k (x,t)
  let Q := crossoverFreeCholeskyShearFiber k hT x
  let F (f : V[k]) := crossoverQuadraticStateExtend k (x,f)
  let G (z : V[k]×E[k]) := (F z.1,z.2)
  have hw : Continuous w := (continuous_crossoverTriangularShearWeight k).comp
    (continuous_const.prodMk continuous_id)
  have hMesh := tendsto_crossoverFreeCholeskyShearFiber k hT x
  have hCov := (crossoverFreeCholeskyShearFiber_endpointCovariance k hk hT).2 x
  rw [crossoverBrownianShearFiber_endpoint_gram k (half_pos hT) w hw hMesh] at hCov
  have hF : Measurable F :=
    (continuous_crossoverQuadraticStateExtend k).measurable.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (hF.comp measurable_fst).prodMk measurable_snd
  have hE : Measurable (fun f : V[k] ↦ (f,f 1)) :=
    measurable_id.prodMk (continuous_eval_const (1:unitInterval)).measurable
  change ((Q:Measure V[k]).map (G ∘ fun f ↦ (f,f 1))) s=_
  rw [← Measure.map_map hG hE,Measure.map_apply hG hs,← ProbabilityMeasure.toMeasure_map,
    crossoverBrownianShearFiber_disintegrates k (half_pos hT) w hw hMesh hCov (G ⁻¹' s) (hG hs)]
  apply lintegral_congr
  intro y
  have hSec : Measurable (fun z : X[k+1] ↦ (z,y)) := measurable_id.prodMk measurable_const
  rw [crossoverPinnedCholeskyRowKernel_apply]
  change _=(Measure.map F (crossoverPathTerminalBridgeLaw Q y:Measure V[k])) ((fun z ↦ (z,y)) ⁻¹' s)
  rw [Measure.map_apply hF (hSec hs)]
  rfl

theorem ae_crossoverPinnedCholeskyShearKernel_endpoint (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) (x : Z[k]) (y : E[k]) :
    ∀ᵐ f ∂crossoverPinnedCholeskyShearKernel k hk hT (x,y),f 1=y := by
  let Q := crossoverFreeCholeskyShearFiber k hT x
  let B := crossoverPathTerminalBridgeLaw Q y
  have hCov := (crossoverFreeCholeskyShearFiber_endpointCovariance k hk hT).2 x
  have hDet : IsUnit (crossoverMatrixRowEndpointCrossMoment Q 1).det :=
    isUnit_iff_ne_zero.mpr hCov.det_pos.ne'
  have hE : Measurable (fun f : V[k] ↦ f 1) := (continuous_eval_const (1:unitInterval)).measurable
  have hs : MeasurableSet {z : E[k] | z=y} := measurableSet_singleton y
  change ∀ᵐ f ∂(B:Measure V[k]),f 1=y
  apply (ae_map_iff hE.aemeasurable hs).mp
  rw [← ProbabilityMeasure.toMeasure_map,map_crossoverPathTerminalBridgeLaw_endpoint Q hDet y,
    ae_dirac_iff hs]

end NHBandPoisson
