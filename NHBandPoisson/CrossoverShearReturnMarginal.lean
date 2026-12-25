module

public import NHBandPoisson.CrossoverContinuousShearConditionedLimit

/-! The Gaussian return weight alone is a continuous limiting readout
of the law of the preceding triangular paths. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])

set_option maxHeartbeats 6800000 in
theorem exists_tendsto_crossoverCyclicShearReturnLaw
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (hk : 0<k) (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (hTri : ∀ x u,(w (x,u)).IsLowerTriangular) (hPos : ∀ x u i,0<(w (x,u) i i).re)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (A : ℕ→R[k]) {A₀ : R[k]} (hA : Tendsto A atTop (𝓝 A₀)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let P (n : ℕ) (x : X) := crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun u ↦ w (x,u))
    let F (n : ℕ) (x : X) := crossoverGaussianReturnDensityRatio (A n)
      (crossoverMatrixRowEndpointCrossMoment (P n x) 1)
    ∃ P₀ : X→ProbabilityMeasure V[k],
      (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u))) atTop (𝓝 (P₀ x))) ∧
      let F₀ (x : X) := crossoverGaussianReturnDensityRatio A₀ (crossoverMatrixRowEndpointCrossMoment (P₀ x) 1)
      Continuous F₀ ∧ Tendsto (fun n ↦ (μ n).map (F n)) atTop (𝓝 (μ₀.map F₀)) := by
  intro t P F
  obtain ⟨P₀,_,hMesh,hC,hC₀,hEnd,hSeq⟩ := exists_crossoverCyclicComplexShear_fiber_covariance k hk
    w hw hTri hPos q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  let C₀ (x : X) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
  let F₀ (x : X) := crossoverGaussianReturnDensityRatio A₀ (C₀ x 1)
  have hEval : Continuous (fun C : C(unitInterval,R[k]) ↦ C 1) := continuous_eval_const _
  have hM (n : ℕ) : Measurable (F n) := Real.continuous_sqrt.measurable.comp
    (measurable_const.div (continuous_id.matrix_det.measurable.comp (hEval.measurable.comp (hC n))))
  have hPosDet (x : X) : (C₀ x 1).det≠0 := (hEnd x).det_pos.ne'
  have hF₀ : Continuous F₀ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact tendsto_crossoverGaussianReturnDensityRatio tendsto_const_nhds
      ((hEval.comp hC₀).tendsto x) (hPosDet x)
  refine ⟨P₀,hMesh,hF₀,tendsto_probabilityMeasure_map_of_varying_readout hμ F hM F₀ hF₀ ?_⟩
  intro ψ hψ x x₀ hx
  exact tendsto_crossoverGaussianReturnDensityRatio (hA.comp hψ)
    ((hEval.tendsto (C₀ x₀)).comp (hSeq ψ hψ hx)) (hPosDet x₀)

end NHBandPoisson
