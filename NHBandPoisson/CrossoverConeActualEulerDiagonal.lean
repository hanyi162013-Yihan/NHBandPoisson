module

public import NHBandPoisson.CrossoverConeActualEulerCoordinates
public import NHBandPoisson.CrossoverCholeskyIndependentDiagPaths

/-! The diagonal coordinates of the actual Euler-coordinate increment
have exactly the Gaussian Euler marginal, including the Weyl drift. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "P" => C(unitInterval,ℝ)

private theorem map_crossoverCholeskyDiagonalFreePathLaw_endpoint {T : ℝ}
    (hT : 0 ≤ T) (v : ℝ) :
    (crossoverCholeskyDiagonalFreePathLaw T v : Measure P).map (fun u ↦ u 1) =
      (crossoverCholeskyDiagonalEndpointLaw T v : Measure ℝ) := by
  have h := congrArg (Measure.map Prod.snd) (map_crossoverCholeskyDiagonalFreePathLaw_bridge_endpoint hT v)
  simpa only [Measure.map_map measurable_snd
    (continuous_unitIntervalBridge.measurable.prodMk (continuous_eval_const (1:unitInterval)).measurable),
    Function.comp_def,Measure.map_snd_prod,measure_univ,one_smul] using h

private theorem map_crossoverFreeCholeskyState_log_coordinate {T : ℝ} (hT : 0 < T)
    (v : ℕ → ℝ) (k : ℕ) (i : Fin (k+1)) :
    (crossoverFreeCholeskyState hT v k : Measure X[k+1]).map (fun p ↦ p.1 1 i) =
      (crossoverCholeskyDiagonalEndpointLaw T (v i.val) : Measure ℝ) := by
  let q := (crossoverFreeCholeskyState hT v k : Measure X[k+1])
  let S := crossoverCholeskyLogHistories (k+1)
  let B (p : Fin (k+1) → P) := p i
  let D (b : P) := b 1
  have hS := (continuous_crossoverCholeskyLogHistories (k+1)).measurable
  have hB : Measurable B := measurable_pi_apply i
  have hD : Measurable D := (continuous_eval_const (1 : unitInterval)).measurable
  have hHist : (q.map Prod.fst).map S =
      Measure.pi (fun j : Fin (k+1) ↦ (crossoverCholeskyDiagonalFreePathLaw T (v j.val) : Measure P)) := by
    simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi,q,S] using
      congrArg (fun p : ProbabilityMeasure (Fin (k+1) → P) ↦ (p : Measure (Fin (k+1) → P)))
        (map_crossoverFreeCholeskyState_logHistories hT v k)
  change q.map (D ∘ B ∘ S ∘ Prod.fst) = _
  rw [← Measure.map_map hD (hB.comp (hS.comp measurable_fst)),
    ← Measure.map_map hB (hS.comp measurable_fst),← Measure.map_map hS measurable_fst,hHist]
  rw [(measurePreserving_eval (fun j : Fin (k+1) ↦
    (crossoverCholeskyDiagonalFreePathLaw T (v j.val) : Measure P)) i).map_eq]
  exact map_crossoverCholeskyDiagonalFreePathLaw_endpoint hT.le _

theorem map_crossoverFreeWeylEulerCoordinateLaw_diagonal {T : ℝ} (hT : 0 < T)
    (k : ℕ) (i : Fin (k+1)) :
    (crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1]).map (fun u ↦ u (Sum.inl i)) =
      gaussianReal (T * crossoverCholeskyEulerDrift (k+1) (Sum.inl i)) T.toNNReal := by
  let v (j : ℕ) := ((k : ℝ) - 2 * j) / 4
  let q := (crossoverFreeCholeskyTangentCoordinates v k T : Measure (X[k+1] × Y[k]))
  let A (p : Y[k]) := (crossoverCholeskyStateFromEndpoints k p).1 i
  let F (p : X[k+1] × Y[k]) := crossoverCholeskyEndpointScale (Real.sqrt T) k p.2
  let B (u : E[k+1]) := u (Sum.inl i)
  let D (p : X[k+1]) := p.1 1 i
  have hF : Measurable F := (continuous_crossoverCholeskyEndpointScale _ k).measurable.comp measurable_snd
  have hB : Measurable B := (EuclideanSpace.proj (Sum.inl i) : E[k+1] →L[ℝ] ℝ).continuous.measurable
  have hA : Measurable A :=
    (measurable_pi_apply i).comp (continuous_crossoverCholeskyStateFromEndpoints k).fst.measurable
  have hD : Measurable D := (measurable_pi_apply i).comp
    ((continuous_eval_const (1 : unitInterval)).measurable.comp measurable_fst)
  have hEq : B ∘ crossoverCholeskyEulerCoordinates k = fun p ↦ 2 * A p := by
    funext p
    exact crossoverCholeskyFrameCoordinates_log k p i
  have hMap : (q.map F).map A = (crossoverCholeskyDiagonalEndpointLaw T (v i.val) : Measure ℝ) := by
    have hq : q.map Prod.fst = (crossoverFreeCholeskyState hT v k : Measure X[k+1]) := by
      simpa only [ProbabilityMeasure.toMeasure_map,q] using
        congrArg (fun p : ProbabilityMeasure X[k+1] ↦ (p : Measure X[k+1]))
          (crossoverFreeCholeskyTangentCoordinates_map_state hT v k)
    rw [Measure.map_map hA hF, ← map_crossoverFreeCholeskyState_log_coordinate hT v k i, ← hq,
      Measure.map_map hD measurable_fst]
    apply Measure.map_congr
    filter_upwards [ae_crossoverFreeCholeskyTangentCoordinates_terminal v k T] with p hp
    exact (congrArg (fun z ↦ z.1 i) hp).symm
  change (((q.map F).map (crossoverCholeskyEulerCoordinates k)).map B) = _
  rw [Measure.map_map hB (measurable_crossoverCholeskyEulerCoordinates k),hEq]
  let L (p : ℝ) := 2 * p
  change (q.map F).map (L ∘ A) = _
  have hL : Measurable L := measurable_id.const_mul 2
  rw [← Measure.map_map hL hA,hMap]
  change (gaussianReal (T * v i.val) (T / 4).toNNReal).map (fun p ↦ 2 * p) = _
  rw [gaussianReal_map_const_mul]
  congr 1
  · unfold crossoverCholeskyEulerDrift crossoverCholeskyFlowDivergence ginibreWeylFrequencyCenter v
    push_cast
    ring
  · apply NNReal.coe_injective
    simp only [NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal _ hT.le,
      Real.coe_toNNReal _ (by positivity : 0 ≤ T / 4)]
    ring

theorem integral_crossoverFreeWeylEulerCoordinateLaw_diagonal {T : ℝ} (hT : 0 < T)
    (k : ℕ) (i : Fin (k+1)) :
    (∫ u : E[k+1], u (Sum.inl i) ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) =
      T * crossoverCholeskyEulerDrift (k+1) (Sum.inl i) := by
  let B (u : E[k+1]) := u (Sum.inl i)
  have hB : Measurable B := (EuclideanSpace.proj (Sum.inl i) : E[k+1] →L[ℝ] ℝ).continuous.measurable
  have h := integral_map hB.aemeasurable (continuous_id.aestronglyMeasurable (μ :=
    (crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1]).map B))
  simp only [id_eq] at h
  change (∫ u,B u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) = _
  rw [← h,map_crossoverFreeWeylEulerCoordinateLaw_diagonal hT k i,integral_id_gaussianReal]

theorem tendsto_crossoverFreeWeylEulerCoordinateLaw_diagonal_mean (k : ℕ) (i : Fin (k+1)) :
    Tendsto (fun T : ℝ ↦ (∫ u : E[k+1], u (Sum.inl i)
      ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) / T)
      (𝓝[>] (0 : ℝ)) (𝓝 (crossoverCholeskyEulerDrift (k+1) (Sum.inl i))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (by rw [integral_crossoverFreeWeylEulerCoordinateLaw_diagonal hT k i,
    mul_div_cancel_left₀ _ (show 0 < T from hT).ne'])

end NHBandPoisson
