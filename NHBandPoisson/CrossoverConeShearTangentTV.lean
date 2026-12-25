module

public import NHBandPoisson.CrossoverConeGaussianTangentTV
public import NHBandPoisson.CrossoverConeKernelTangentTV
public import NHBandPoisson.CrossoverPinnedCholeskyRowKernel
public import NHBandPoisson.CrossoverFreeCholeskyShearTangent

/-! The unit-time shear endpoint, as a function of its driving paths,
is continuous in total variation at the identity paths. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "R[" k "]" => EuclideanSpace ℝ (Fin k × Fin 2)
local notation "V[" k "]" => C(unitInterval,R[k])
local notation "M[" k "]" => Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ
local notation "Z[" k "]" => X[k] × P

@[expose] def crossoverConeShearEndpointKernel (k : ℕ) : Kernel Z[k] R[k] :=
  (probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyShearFiber k zero_lt_one)).map
    (fun z : V[k] ↦ z 1)

instance crossoverConeShearEndpointKernel_isMarkovKernel (k : ℕ) :
    IsMarkovKernel (crossoverConeShearEndpointKernel k) :=
  Kernel.IsMarkovKernel.map _ (continuous_eval_const (1:unitInterval)).measurable

theorem crossoverConeShearEndpointKernel_apply (k : ℕ) (x : Z[k]) :
    crossoverConeShearEndpointKernel k x =
      multivariateGaussian (0:R[k])
        (crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k zero_lt_one x) 1) := by
  let w (u : unitInterval) := crossoverTriangularShearWeight k (x,u)
  have hw : Continuous w :=
    (continuous_crossoverTriangularShearWeight k).comp (continuous_const.prodMk continuous_id)
  have hMesh := tendsto_crossoverFreeCholeskyShearFiber k zero_lt_one x
  have h := map_crossoverBrownianShearFiber_endpoint k (by norm_num : (0:ℝ) < 1/2) w hw hMesh
  have hC := crossoverBrownianShearFiber_endpoint_gram k (by norm_num : (0:ℝ) < 1/2) w hw hMesh
  unfold crossoverConeShearEndpointKernel
  rw [Kernel.map_apply _ (continuous_eval_const (1:unitInterval)).measurable,hC]
  exact congrArg (fun q : ProbabilityMeasure R[k] ↦ (q : Measure R[k])) h

theorem tendsto_tvDist_crossoverConeShearEndpointKernel (k : ℕ) (hk : 0 < k) (x₀ : Z[k]) :
    Tendsto (fun x ↦ tvDist (crossoverConeShearEndpointKernel k x)
      (crossoverConeShearEndpointKernel k x₀)) (𝓝 x₀) (𝓝 0) := by
  obtain ⟨hC,hDef⟩ := crossoverFreeCholeskyShearFiber_endpointCovariance k hk zero_lt_one
  let A (x : Z[k]) : {A : M[k] // Matrix.PosDef A} :=
    ⟨crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k zero_lt_one x) 1,hDef x⟩
  have hA : Continuous A := ((continuous_eval_const (1:unitInterval)).comp hC).subtype_mk _
  simpa only [Function.comp_def,A,crossoverConeShearEndpointKernel_apply] using
    (tendsto_tvDist_multivariateGaussian_zero_covariance (A x₀)).comp (hA.tendsto x₀)

theorem crossoverConeShearEndpointKernel_identity (k : ℕ) :
    crossoverConeShearEndpointKernel k (crossoverCholeskyIdentityPath k,0) =
      (zeroMeanMultivariateGaussianLaw ((1/2:ℝ) • (1:M[k])) : Measure R[k]) := by
  let x₀ : Z[k] := (crossoverCholeskyIdentityPath k,0)
  have hMesh := tendsto_crossoverFreeCholeskyShearFiber k zero_lt_one x₀
  simp only [x₀,crossoverCholeskyDiagonalTimeFamily_zero_weight] at hMesh
  have h := map_crossoverBrownianShearFiber_endpoint k (by norm_num : (0:ℝ)<1/2)
    (fun _ ↦ (1 : Matrix (Fin k) (Fin k) ℂ)) continuous_const hMesh
  rw [crossoverBrownianShearIntegratedGram_identity] at h
  unfold crossoverConeShearEndpointKernel
  rw [Kernel.map_apply _ (continuous_eval_const (1:unitInterval)).measurable]
  exact congrArg (fun q : ProbabilityMeasure R[k] ↦ (q : Measure R[k])) h

end NHBandPoisson
