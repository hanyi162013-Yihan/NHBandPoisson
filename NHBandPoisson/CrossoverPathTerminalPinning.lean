module

public import NHBandPoisson.CrossoverBrownianShearBridge
public import Mathlib.Probability.ConditionalProbability

/-! Conditioning on an endpoint neighborhood leaves the Gaussian
residual law unchanged. Shrinking the neighborhood gives the
specified bridge law at its center. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

def crossoverConditionalProbability {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (s : Set X) (hs : (P:Measure X) s≠0) : ProbabilityMeasure X :=
  ⟨cond (P:Measure X) s,cond_isProbabilityMeasure hs⟩

private theorem tendsto_crossoverConditionalBall {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : ProbabilityMeasure E) (y : E)
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 0)) (hPos : ∀ n,(P:Measure E) (Metric.ball y (r n))≠0) :
    Tendsto (fun n ↦ crossoverConditionalProbability P (Metric.ball y (r n)) (hPos n))
      atTop (𝓝 (diracProba y)) := by
  let Q n := crossoverConditionalProbability P (Metric.ball y (r n)) (hPos n)
  have hs (n : ℕ) : ∀ᵐ x ∂(Q n:Measure E),x∈Metric.ball y (r n) := by
    change ∀ᵐ x ∂(((P:Measure E) (Metric.ball y (r n)))⁻¹ •
      (P:Measure E).restrict (Metric.ball y (r n))),x∈Metric.ball y (r n)
    exact Measure.ae_smul_measure (ae_restrict_mem Metric.isOpen_ball.measurableSet) _
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  rw [show (diracProba y:Measure E)=Measure.dirac y from rfl,integral_dirac]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x:=y)) (ε/2) (by positivity)
  filter_upwards [hr.eventually_lt_const hδ] with n hn
  rw [Real.dist_eq]
  have hI : Integrable (fun x : E ↦ g x) (Q n:Measure E) := g.integrable (μ:=(Q n:Measure E))
  have hBound : ∀ᵐ x ∂(Q n:Measure E),‖g x-g y‖≤ε/2 :=
    (hs n).mono fun x hx ↦ (show dist (g x) (g y)≤ε/2 from (hg (hx.trans hn)).le)
  have h := norm_integral_le_of_norm_le_const (μ:=(Q n:Measure E)) hBound
  rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul] at h
  exact h.trans_lt (by linarith)

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "V" => C(unitInterval,E)

set_option maxHeartbeats 9100000 in
theorem crossoverPathTerminal_condition_eq_product (P : ProbabilityMeasure V)
    (hI : IndepFun (crossoverMatrixTerminalRegressionPath
      (crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)))
      (fun f : V ↦ f 1) (P:Measure V))
    (s : Set E) (hs : MeasurableSet s)
    (hPos : ((P.map (fun f : V ↦ f 1)):Measure E) s≠0) :
    let A := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)
    let R := crossoverMatrixTerminalRegressionPath A
    let e (f : V) := f 1
    let Q := crossoverConditionalProbability (P.map e) s hPos
    let pos : (P:Measure V) (e ⁻¹' s)≠0 := by
      have he : Continuous e := continuous_eval_const (1:unitInterval)
      rwa [ProbabilityMeasure.toMeasure_map,Measure.map_apply he.measurable hs] at hPos
    crossoverConditionalProbability P (e ⁻¹' s) pos =
      ((P.map R).prod Q).map (fun p ↦ p.1+crossoverGaussianRowDriverPath A p.2) := by
  intro A R e Q pos
  let U := crossoverGaussianRowDriverPath A
  let J (x : V) := (R x,e x)
  let F (p : V×E) := p.1+U p.2
  let μ : Measure V := P
  let ρ : Measure V := μ.map R
  let ν : Measure E := μ.map e
  have he : Continuous e := continuous_eval_const (1:unitInterval)
  have hR : Continuous R :=
    continuous_crossoverMatrixTerminalRegressionPath.comp (continuous_const.prodMk continuous_id)
  have hJ : Measurable J := hR.measurable.prodMk he.measurable
  have hF : Measurable F := (continuous_fst.add (U.continuous.comp continuous_snd)).measurable
  have hInv : F ∘ J=id := by
    funext f
    ext t i
    change (f t) i-(U (e f) t) i+(U (e f) t) i=(f t) i
    ring
  have hProd : μ.map J=ρ.prod ν :=
    hI.map_prod_eq_prod_map_map hR.measurable.aemeasurable he.measurable.aemeasurable
  have hRestrict : (μ.restrict (e ⁻¹' s)).map J=ρ.prod (ν.restrict s) := by
    change (μ.restrict (J ⁻¹' (Prod.snd ⁻¹' s))).map J=_
    rw [← Measure.restrict_map hJ (measurable_snd hs),hProd]
    have hSet : Prod.snd ⁻¹' s=(univ:Set V)×ˢs := by ext p; simp
    rw [hSet,← Measure.prod_restrict,Measure.restrict_univ]
  have hMass : ν s=μ (e ⁻¹' s) := Measure.map_apply he.measurable hs
  have hQ : (Q:Measure E)=(ν s)⁻¹ • ν.restrict s := rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_map,hQ]
  change (μ (e ⁻¹' s))⁻¹ • μ.restrict (e ⁻¹' s)=((ρ.prod ((ν s)⁻¹ • ν.restrict s))).map F
  rw [Measure.prod_smul_right,Measure.map_smul _ hF.aemeasurable,← hRestrict,Measure.map_map hF hJ,hInv,
    Measure.map_id,hMass]

set_option maxHeartbeats 9200000 in
theorem tendsto_crossoverPathTerminal_condition_ball (P : ProbabilityMeasure V)
    (hI : IndepFun (crossoverMatrixTerminalRegressionPath
      (crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)))
      (fun f : V ↦ f 1) (P:Measure V)) (y : E)
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hPos : ∀ n,((P.map (fun f : V ↦ f 1)):Measure E) (Metric.ball y (r n))≠0) :
    let S n := (fun f : V ↦ f 1) ⁻¹' Metric.ball y (r n)
    let pos (n : ℕ) : (P:Measure V) (S n)≠0 := by
      have he : Continuous (fun f : V ↦ f 1) := continuous_eval_const (1:unitInterval)
      simpa only [S,ProbabilityMeasure.toMeasure_map,Measure.map_apply he.measurable
        Metric.isOpen_ball.measurableSet] using hPos n
    Tendsto (fun n ↦ crossoverConditionalProbability P (S n) (pos n)) atTop
      (𝓝 (crossoverPathTerminalBridgeLaw P y)) := by
  intro S pos
  let A := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment P)
  let R := P.map (crossoverMatrixTerminalRegressionPath A)
  let ν := P.map (fun f : V ↦ f 1)
  let F (p : V×E) := p.1+crossoverGaussianRowDriverPath A p.2
  have hF : Continuous F := continuous_fst.add ((crossoverGaussianRowDriverPath A).continuous.comp continuous_snd)
  have hQ := tendsto_crossoverConditionalBall ν y r hr hPos
  have hLimit := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=R)).prodMk_nhds hQ))
  have hEnd : (R.prod (diracProba y)).map F=crossoverPathTerminalBridgeLaw P y := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    change (((R:Measure V).prod (Measure.dirac y)).map F)=(R:Measure V).map
      (fun f ↦ f+crossoverGaussianRowDriverPath A y)
    have hj : Measurable (fun f : V ↦ (f,y)) := measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac,Measure.map_map hF.measurable hj]
    rfl
  rw [hEnd] at hLimit
  exact hLimit.congr fun n ↦
    (crossoverPathTerminal_condition_eq_product P hI (Metric.ball y (r n))
      Metric.isOpen_ball.measurableSet (hPos n)).symm

section Brownian

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "W[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 6200000 in
theorem measure_crossoverBrownianShearFiber_endpoint_ball_ne_zero (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : unitInterval→W[k]) (hw : Continuous w) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    (hPos : (T • crossoverBrownianShearIntegratedGram k w).PosDef)
    (y : E[k]) {r : ℝ} (hr : 0<r) :
    ((P.map (fun f : V[k] ↦ f 1)):Measure E[k]) (Metric.ball y r)≠0 := by
  rw [map_crossoverBrownianShearFiber_endpoint_eq_density k hT w hw hWeak hPos]
  let A := T • crossoverBrownianShearIntegratedGram k w
  let g (x : E[k]) := ENNReal.ofReal (crossoverShearEndpointDensity A x)
  change ((volume:Measure E[k]).withDensity g) (Metric.ball y r)≠0
  have hg : Measurable g := by
    unfold g crossoverShearEndpointDensity dotProduct Matrix.mulVec
    fun_prop
  have hSupport : Function.support g=univ := by
    ext x
    have hp : 0<crossoverShearEndpointDensity A x := by
      unfold crossoverShearEndpointDensity
      have hA := hPos.det_pos
      change 0<A.det at hA
      positivity
    simp only [Function.mem_support,mem_univ,iff_true,g]
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  apply ne_of_gt
  rw [withDensity_apply _ Metric.isOpen_ball.measurableSet,setLIntegral_pos_iff hg,hSupport,univ_inter]
  exact Metric.measure_ball_pos volume y hr

set_option maxHeartbeats 6300000 in
theorem tendsto_crossoverBrownianShearFiber_condition_ball (k : ℕ) {T : ℝ} (hT : 0<T)
    (w : unitInterval→W[k]) (hw : Continuous w) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    (hPos : (T • crossoverBrownianShearIntegratedGram k w).PosDef)
    (y : E[k]) (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 0)) (hrPos : ∀ n,0<r n) :
    let S n := (fun f : V[k] ↦ f 1) ⁻¹' Metric.ball y (r n)
    let hS (n : ℕ) : (P:Measure V[k]) (S n)≠0 := by
      have he : Continuous (fun f : V[k] ↦ f 1) := continuous_eval_const (1:unitInterval)
      have h := measure_crossoverBrownianShearFiber_endpoint_ball_ne_zero
        k hT w hw hWeak hPos y (hrPos n)
      simpa only [S,ProbabilityMeasure.toMeasure_map,Measure.map_apply he.measurable
        Metric.isOpen_ball.measurableSet] using h
    Tendsto (fun n ↦ crossoverConditionalProbability P (S n) (hS n)) atTop
      (𝓝 (crossoverPathTerminalBridgeLaw P y)) := by
  exact tendsto_crossoverPathTerminal_condition_ball P
    (indepFun_crossoverBrownianShearFiber_terminalRegression k hT w hw hWeak hPos) y r hr
    (fun n ↦ measure_crossoverBrownianShearFiber_endpoint_ball_ne_zero k hT w hw hWeak hPos y (hrPos n))

end Brownian

end NHBandPoisson
