module

public import NHBandPoisson.CrossoverBrownianShearBridge
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! A joint mesh limit has the canonical shear law in almost every
preceding path. Its endpoint can therefore be disintegrated inside
the full random-weight integral. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 5600000 in
theorem ae_crossoverJointReadout_fiberLaw_of_mesh
    {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Z)
    (F : ℕ→X×Z→Y) (G : X×Z→Y) (hF : ∀ m,Measurable (F m)) (hG : Measurable G)
    (hProb : TendstoInMeasure ((μ:Measure X).prod (ν:Measure Z)) F atTop G)
    (P : X→ProbabilityMeasure Y)
    (hFiber : ∀ x,Tendsto (fun m ↦ ν.map (fun z ↦ F m (x,z))) atTop (𝓝 (P x))) :
    ∀ᵐ x ∂(μ:Measure X),ν.map (fun z ↦ G (x,z))=P x := by
  obtain ⟨seq,hSeq,hAE⟩ := hProb.exists_seq_tendsto_ae
  have hMeas : MeasurableSet {p : X×Z | Tendsto (fun m ↦ F (seq m) p) atTop (𝓝 (G p))} :=
    measurableSet_tendsto_fun (fun m ↦ hF (seq m)) hG
  have hFibAE := (Measure.ae_prod_iff_ae_ae hMeas).mp hAE
  filter_upwards [hFibAE] with x hx
  have hRead : Measurable (fun z : Z ↦ (x,z)) := measurable_const.prodMk measurable_id
  have hWeak := (tendstoInDistribution_of_ae_tendsto
    (fun m ↦ ((hF (seq m)).comp hRead).aemeasurable) (hG.comp hRead).aemeasurable hx).tendsto
  exact tendsto_nhds_unique hWeak ((hFiber x).comp hSeq.tendsto_atTop)

section Brownian

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "W[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 9500000 in
theorem crossoverBrownianShearJoint_disintegrates (k : ℕ) {T : ℝ} (hT : 0<T)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Z)
    (w : X×unitInterval→W[k]) (hw : ∀ x,Continuous (fun u ↦ w (x,u)))
    (G : X×Z→V[k]) (hG : Measurable G) (P : X→ProbabilityMeasure V[k])
    (hFib : ∀ᵐ x ∂(μ:Measure X),ν.map (fun z ↦ G (x,z))=P x)
    (hMesh : ∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T (fun u ↦ w (x,u)))
      atTop (𝓝 (P x)))
    (hPos : ∀ x,(T • crossoverBrownianShearIntegratedGram k (fun u ↦ w (x,u))).PosDef)
    (s : Set (X×(V[k]×E[k]))) (hs : MeasurableSet s) :
    let A (x : X) := T • crossoverBrownianShearIntegratedGram k (fun u ↦ w (x,u))
    (((μ.prod ν).map (fun p ↦ (p.1,G p,G p 1))):Measure (X×(V[k]×E[k]))) s=
      ∫⁻ x,∫⁻ y,(crossoverPathTerminalBridgeLaw (P x) y:Measure V[k])
        ((fun f ↦ (x,f,y)) ⁻¹' s)
        ∂((volume:Measure E[k]).withDensity (fun y ↦ ENNReal.ofReal (crossoverShearEndpointDensity (A x) y)))
        ∂(μ:Measure X) := by
  intro A
  have hE : Continuous (fun f : V[k] ↦ f 1) := continuous_eval_const (1:unitInterval)
  let H (p : X×Z) := (p.1,G p,G p 1)
  have hH : Measurable H := measurable_fst.prodMk (hG.prodMk (hE.measurable.comp hG))
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.map_apply hH hs,
    Measure.prod_apply (hH hs)]
  apply lintegral_congr_ae
  filter_upwards [hFib] with x hx
  let j (f : V[k]×E[k]) := (x,f)
  have hj : Measurable j := measurable_const.prodMk measurable_id
  have hJ : Measurable (fun f : V[k] ↦ (f,f 1)) := measurable_id.prodMk hE.measurable
  let Gx (z : Z) := G (x,z)
  have hGx : Measurable Gx := hG.comp (measurable_const.prodMk measurable_id)
  have hMeasure : ((ν:Measure Z).map Gx)=P x := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg (fun p : ProbabilityMeasure V[k] ↦ (p:Measure V[k])) hx
  have hDis := crossoverBrownianShearFiber_disintegrates k hT (fun u ↦ w (x,u))
    (hw x) (hMesh x) (hPos x) (j ⁻¹' s) (hj hs)
  rw [ProbabilityMeasure.toMeasure_map,← hMeasure,Measure.map_map hJ hGx,
    Measure.map_apply (hJ.comp hGx) (hj hs)] at hDis
  exact hDis

end Brownian

end NHBandPoisson
