module

public import NHBandPoisson.CrossoverCholeskyRowEndpointDisintegration
public import NHBandPoisson.CrossoverCholeskyDiagonalBridgeProjection
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Diagonal and shear endpoints can both be sampled first, followed
by the corresponding bridge kernels. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "Z[" k "]" => (X[k]×P)

def crossoverCholeskyDiagonalPinnedKernel (T : ℝ) : Kernel ℝ P :=
  (Kernel.id ×ₖ Kernel.const ℝ (crossoverCholeskyDiagonalBridgeLaw T:Measure P)).map
    (openBulkPathFromEndpoint ∘ Prod.swap)

theorem crossoverCholeskyDiagonalPinnedKernel_apply (T y : ℝ) :
    crossoverCholeskyDiagonalPinnedKernel T y=
      (crossoverCholeskyDiagonalBridgeLaw T:Measure P).map (fun f ↦ f+y • unitIntervalTime) := by
  let F := openBulkPathFromEndpoint ∘ (Prod.swap : ℝ×P→P×ℝ)
  have hF : Measurable F := continuous_openBulkPathFromEndpoint.measurable.comp measurable_swap
  have hj : Measurable (Prod.mk y : P→ℝ×P) := measurable_const.prodMk measurable_id
  unfold crossoverCholeskyDiagonalPinnedKernel
  rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hF hj]
  rfl

instance crossoverCholeskyDiagonalPinnedKernel_isMarkovKernel (T : ℝ) :
    IsMarkovKernel (crossoverCholeskyDiagonalPinnedKernel T) where
  isProbabilityMeasure y := by
    rw [crossoverCholeskyDiagonalPinnedKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_id.add measurable_const).aemeasurable).mpr inferInstance

theorem crossoverFreeCholeskyDiagonal_eq_pinnedKernel {T : ℝ} (hT : 0≤T) (v : ℝ) :
    (crossoverCholeskyDiagonalFreePathLaw T v:Measure P)=
      crossoverCholeskyDiagonalPinnedKernel T ∘ₘ (crossoverCholeskyDiagonalEndpointLaw T v:Measure ℝ) := by
  let μ := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let ν := (crossoverCholeskyDiagonalEndpointLaw T v:Measure ℝ)
  let F := openBulkPathFromEndpoint
  let K := crossoverCholeskyDiagonalPinnedKernel T
  rw [crossoverCholeskyDiagonalFreePathLaw_eq_bridge_plus_endpoint hT v,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change (μ.prod ν).map F=ν.bind K
  apply Measure.ext_of_lintegral
  intro f hf
  have hF := continuous_openBulkPathFromEndpoint.measurable
  rw [lintegral_map hf hF,Measure.lintegral_bind K.measurable.aemeasurable hf.aemeasurable]
  rw [lintegral_prod_symm (fun p : P×ℝ ↦ f (F p))
    (show AEMeasurable (fun p : P×ℝ ↦ f (F p)) (μ.prod ν) from (hf.comp hF).aemeasurable)]
  apply lintegral_congr
  intro y
  have hShift : Measurable (fun x : P ↦ x+y • unitIntervalTime) := measurable_id.add_const _
  rw [crossoverCholeskyDiagonalPinnedKernel_apply,lintegral_map hf hShift]
  rfl

def crossoverCholeskyShearEndpointKernel (k : ℕ) {T : ℝ} (hT : 0<T) : Kernel Z[k] E[k] :=
  (crossoverFreeCholeskyShearKernel k hT).map (fun f : V[k] ↦ f 1)

instance crossoverCholeskyShearEndpointKernel_isMarkovKernel (k : ℕ) {T : ℝ} (hT : 0<T) :
    IsMarkovKernel (crossoverCholeskyShearEndpointKernel k hT) where
  isProbabilityMeasure x := by
    have hE : Measurable (fun f : V[k] ↦ f 1) := (continuous_eval_const (1:unitInterval)).measurable
    unfold crossoverCholeskyShearEndpointKernel
    rw [Kernel.map_apply _ hE]
    exact (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).mpr inferInstance

theorem crossoverCholeskyShearEndpointKernel_apply (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (x : Z[k]) :
    let A := (T/2) • crossoverBrownianShearIntegratedGram k
      (fun t ↦ crossoverTriangularShearWeight k (x,t))
    crossoverCholeskyShearEndpointKernel k hT x=
      (volume:Measure E[k]).withDensity (fun y ↦ ENNReal.ofReal (crossoverShearEndpointDensity A y)) := by
  intro A
  let w (u : unitInterval) := crossoverTriangularShearWeight k (x,u)
  have hw : Continuous w := (continuous_crossoverTriangularShearWeight k).comp
    (continuous_const.prodMk continuous_id)
  have hMesh := tendsto_crossoverFreeCholeskyShearFiber k hT x
  have hCov := (crossoverFreeCholeskyShearFiber_endpointCovariance k hk hT).2 x
  rw [crossoverBrownianShearFiber_endpoint_gram k (half_pos hT) w hw hMesh] at hCov
  unfold crossoverCholeskyShearEndpointKernel
  rw [Kernel.map_apply _ (continuous_eval_const (1:unitInterval)).measurable]
  rw [show crossoverFreeCholeskyShearKernel k hT x=(crossoverFreeCholeskyShearFiber k hT x:Measure V[k]) from rfl,
    ← ProbabilityMeasure.toMeasure_map]
  exact map_crossoverBrownianShearFiber_endpoint_eq_density k (half_pos hT) w hw hMesh hCov

theorem crossoverFreeCholeskyRowKernel_eq_pinnedKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    crossoverFreeCholeskyRowKernel k hT=
      crossoverPinnedCholeskyRowKernel k hk hT ∘ₖ (Kernel.id ×ₖ crossoverCholeskyShearEndpointKernel k hT) := by
  ext x s hs
  let F (f : V[k]) := crossoverQuadraticStateExtend k (x,f)
  let A := (T/2) • crossoverBrownianShearIntegratedGram k
      (fun t ↦ crossoverTriangularShearWeight k (x,t))
  let Q := (crossoverFreeCholeskyShearFiber k hT x:Measure V[k])
  let K := crossoverPinnedCholeskyRowKernel k hk hT
  let E := crossoverCholeskyShearEndpointKernel k hT
  have hF : Measurable F := (continuous_crossoverQuadraticStateExtend k).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hRead : Measurable (fun f : V[k] ↦ (F f,f 1)) :=
    hF.prodMk (continuous_eval_const (1:unitInterval)).measurable
  have h := crossoverFreeCholeskyRowEndpoint_disintegrates k hk hT x (Prod.fst ⁻¹' s) (measurable_fst hs)
  change (Q.map (fun f ↦ (F f,f 1))) (Prod.fst ⁻¹' s) =
    ∫⁻ y,K (x,y) s ∂((volume:Measure E[k]).withDensity (fun y ↦ ENNReal.ofReal (crossoverShearEndpointDensity A y))) at h
  rw [Measure.map_apply hRead (measurable_fst hs)] at h
  have hj : Measurable (Prod.mk x : E[k]→Z[k]×E[k]) := measurable_const.prodMk measurable_id
  rw [crossoverFreeCholeskyRowKernel_apply,Kernel.comp_apply' _ _ _ hs,Kernel.prod_apply,Kernel.id_apply,
    Measure.dirac_prod]
  change (Q.map F) s=∫⁻ z,K z s ∂(E x).map (Prod.mk x)
  rw [lintegral_map (K.measurable_coe hs) hj,
    show E x=_ from crossoverCholeskyShearEndpointKernel_apply k hk hT x,Measure.map_apply hF hs]
  exact h

end NHBandPoisson
