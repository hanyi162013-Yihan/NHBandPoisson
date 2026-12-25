module

public import NHBandPoisson.CrossoverFreeCholeskyAnchor
public import NHBandPoisson.CrossoverPinnedCholeskyRowKernel

/-! Terminal regression leaves the initial zero value of each
weighted Brownian shear row fixed. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "Z[" k "]" => (X[k]×P)

theorem crossoverMatrixRowEndpointCrossMoment_eval_zero {I : Type*} [Fintype I] [DecidableEq I]
    {μ : ProbabilityMeasure C(unitInterval,EuclideanSpace ℝ I)}
    (h₀ : ∀ᵐ f ∂(μ:Measure C(unitInterval,EuclideanSpace ℝ I)),f 0=0) :
    crossoverMatrixRowEndpointCrossMoment μ 0=0 := by
  ext i j
  let F (f : C(unitInterval,EuclideanSpace ℝ I)) := crossoverRowEndpointProduct i j f
  let e : P →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0:unitInterval)
  change e (∫ f,F f ∂(μ:Measure C(unitInterval,EuclideanSpace ℝ I)))=0
  by_cases hF : Integrable F (μ:Measure C(unitInterval,EuclideanSpace ℝ I))
  · rw [← e.integral_comp_comm hF]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h₀] with f hf
    change (f 0) i*(f 1) j=0
    simp [hf]
  · rw [integral_undef hF,map_zero]

theorem ae_crossoverPinnedCholeskyShearKernel_start (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) (x : Z[k]) (y : E[k]) :
    ∀ᵐ f ∂crossoverPinnedCholeskyShearKernel k hk hT (x,y),f 0=0 := by
  let Q := crossoverFreeCholeskyShearFiber k hT x
  let A := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment Q)
  let U := crossoverGaussianRowDriverPath A
  let R := crossoverMatrixTerminalRegressionPath A
  let F (f : V[k]) := f+U y
  have hE : Measurable (fun f : V[k] ↦ f 0) := (continuous_eval_const (0:unitInterval)).measurable
  have hStart := ae_crossoverFreeCholeskyShearFiber_eval_zero k hT x
  have hA : A 0=0 := by
    change crossoverMatrixRowEndpointCrossMoment Q 0*(crossoverMatrixRowEndpointCrossMoment Q 1)⁻¹=0
    rw [crossoverMatrixRowEndpointCrossMoment_eval_zero hStart,zero_mul]
  have hR : Measurable R :=
    (continuous_crossoverMatrixTerminalRegressionPath.comp (continuous_const.prodMk continuous_id)).measurable
  have hF : Measurable F := measurable_id.add measurable_const
  have hs : MeasurableSet {f : V[k] | f 0=0} := measurableSet_eq_fun hE measurable_const
  change ∀ᵐ f ∂((Q.map R).map F:Measure V[k]),f 0=0
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,Measure.map_map hF hR]
  apply (ae_map_iff (hF.comp hR).aemeasurable hs).mpr
  filter_upwards [hStart] with f hf
  have hU : U y 0=0 := by
    rw [crossoverGaussianRowDriverPath_apply,hA]
    change WithLp.toLp 2 ((0:Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ) *ᵥ y.ofLp)=0
    rw [Matrix.zero_mulVec]
    rfl
  change R f 0+U y 0=0
  rw [hU,add_zero]
  change f 0-WithLp.toLp 2 (A 0 *ᵥ (f 1).ofLp)=0
  rw [hf,hA,Matrix.zero_mulVec]
  change (0:E[k])-0=0
  exact sub_zero 0

end NHBandPoisson
