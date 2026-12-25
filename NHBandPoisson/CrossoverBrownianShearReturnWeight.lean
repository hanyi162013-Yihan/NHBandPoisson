module

public import NHBandPoisson.CrossoverBrownianShearJointBridge

/-! The return-weighted projection used in the quadratic rank step
is the zero-endpoint bridge kernel times its value density relative
to the flat Gaussian row. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ

set_option maxHeartbeats 10200000 in
theorem lintegral_crossoverBrownianShearReturnProjection (k : ℕ) {T : ℝ} (hT : 0<T)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Z)
    (w : X×unitInterval→M[k]) (hw : ∀ x,Continuous (fun u ↦ w (x,u)))
    (G : X×Z→V[k]) (hG : Measurable G) (P : X→ProbabilityMeasure V[k])
    (hFib : ∀ᵐ x ∂(μ:Measure X),ν.map (fun z ↦ G (x,z))=P x)
    (hMesh : ∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T (fun u ↦ w (x,u)))
      atTop (𝓝 (P x)))
    (hC : Measurable (fun x ↦ crossoverMatrixRowEndpointCrossMoment (P x)))
    (φ : X×V[k]→ℝ≥0∞) (hφ : Measurable φ) :
    let B := T • (1:R[k])
    let C (x : X) := crossoverMatrixRowEndpointCrossMoment (P x)
    let A (x : X) := T • crossoverBrownianShearIntegratedGram k (fun u ↦ w (x,u))
    let F (p : X×V[k]) :=
      (p.1,crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C p.1)) p.2)
    let Q := ((μ.prod ν).map (fun p ↦ (p.1,G p))).map F
    (∫⁻ p,ENNReal.ofReal (crossoverGaussianReturnDensityRatio B (C p.1 1))*φ p
      ∂(Q:Measure (X×V[k]))) =
      ∫⁻ x,ENNReal.ofReal (crossoverShearEndpointDensity (A x) 0/crossoverShearEndpointDensity B 0)*
        (∫⁻ f,φ (x,f) ∂(crossoverPathTerminalBridgeLaw (P x) 0:Measure V[k])) ∂(μ:Measure X) := by
  intro B C A F Q
  let r (x : X) := ENNReal.ofReal (crossoverGaussianReturnDensityRatio B (C x 1))
  let g (p : X×V[k]) := r p.1*φ p
  let J (p : X×Z) := (p.1,G p)
  have hJ : Measurable J := measurable_fst.prodMk hG
  have hReg (c : C(unitInterval,R[k])) :
      Measurable (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient c)) :=
    (continuous_crossoverMatrixTerminalRegressionPath.comp (continuous_const.prodMk continuous_id)).measurable
  have hF : Measurable F := measurable_fst.prodMk
    (continuous_crossoverMatrixTerminalRegressionPath.measurable.comp
      ((measurable_crossoverMatrixTerminalCoefficient.comp (hC.comp measurable_fst)).prodMk measurable_snd))
  have hEval : Continuous (fun z : C(unitInterval,R[k]) ↦ (z 1).det) :=
    (continuous_eval_const (1:unitInterval)).matrix_det
  have hr : Measurable r := Measurable.ennreal_ofReal (Real.continuous_sqrt.measurable.comp
    (measurable_const.div (hEval.measurable.comp hC)))
  have hg : Measurable g := (hr.comp measurable_fst).mul hφ
  have hφsection (x : X) : Measurable (fun f : V[k] ↦ φ (x,f)) :=
    hφ.comp (measurable_const.prodMk measurable_id)
  have hB : B.PosSemidef := Matrix.PosSemidef.one.smul hT.le
  change (∫⁻ p,g p ∂(Q:Measure (X×V[k])))=_
  unfold Q
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map hF hJ,lintegral_map hg (hF.comp hJ)]
  rw [lintegral_prod (fun p ↦ g ((F ∘ J) p)) (hg.comp (hF.comp hJ)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hFib] with x hx
  let Gx (z : Z) := G (x,z)
  let U := crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C x))
  have hGx : Measurable Gx := hG.comp (measurable_const.prodMk measurable_id)
  have hU : Measurable U := hReg (C x)
  have hMap : (ν:Measure Z).map Gx=P x := by
    rw [← ProbabilityMeasure.toMeasure_map,hx]
  have hBridge : (crossoverPathTerminalBridgeLaw (P x) 0:Measure V[k])=(P x:Measure V[k]).map U := by
    rw [crossoverPathTerminalBridgeLaw_zero,ProbabilityMeasure.toMeasure_map]
  have hCx : C x 1=A x := crossoverBrownianShearFiber_endpoint_gram k hT _ (hw x) (hMesh x)
  change (∫⁻ z,r x*φ (x,U (Gx z)) ∂(ν:Measure Z))=_
  have hInt : (∫⁻ z,φ (x,U (Gx z)) ∂(ν:Measure Z))=
      ∫⁻ f,φ (x,f) ∂(crossoverPathTerminalBridgeLaw (P x) 0:Measure V[k]) := by
    rw [hBridge,← hMap,Measure.map_map hU hGx]
    exact (lintegral_map (hφsection x) (hU.comp hGx)).symm
  have hMeas : Measurable (fun z ↦ φ (x,U (Gx z))) :=
    (hφsection x).comp (hU.comp hGx)
  rw [lintegral_const_mul _ hMeas,hInt]
  simp only [r,hCx,crossoverShearEndpointDensity_zero_ratio hB]

end NHBandPoisson
