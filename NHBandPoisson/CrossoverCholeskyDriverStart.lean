module

public import NHBandPoisson.CrossoverCholeskyDiagonalDriver
public import NHBandPoisson.CrossoverBrownianShearIntervalLaw

/-! The unpinned row and diagonal drivers both start at zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ I[k]
local notation "V[" k "]" => C(unitInterval,E[k])

theorem ae_crossoverBrownianBridgePathLaw_eval_zero {T : ℝ} (hT : 0≤T) :
    ∀ᵐ f ∂(crossoverBrownianBridgePathLaw T:Measure P),f 0=0 := by
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let e : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ (0:unitInterval)
  let _ : IsGaussian μ := isGaussian_crossoverBrownianBridgePathLaw T
  have hMean : (∫ x,e x ∂μ)=0 := integral_crossoverBrownianBridge_eval hT 0
  have hVar : variance (fun x ↦ e x) μ=0 := by
    rw [← covariance_self e.continuous.measurable.aemeasurable]
    change cov[fun f : P ↦ f 0,fun f : P ↦ f 0;μ]=0
    rw [covariance_crossoverBrownianBridge_eval hT]
    simp [unitIntervalBridgeCovarianceKernel]
  have hMap : μ.map e=Measure.dirac (0:ℝ) := by
    rw [IsGaussian.map_eq_gaussianReal e,hMean,hVar,Real.toNNReal_zero,gaussianReal_zero_var]
  have hSet : MeasurableSet {x : ℝ | x=0} := measurableSet_eq_fun measurable_id measurable_const
  change ∀ᵐ f ∂μ,e f=0
  apply (ae_map_iff e.continuous.measurable.aemeasurable hSet).mp
  rw [hMap]
  simp [ae_dirac_eq]

theorem ae_crossoverCholeskyDiagonalFreePathLaw_eval_zero {T : ℝ} (hT : 0≤T) (v : ℝ) :
    ∀ᵐ f ∂(crossoverCholeskyDiagonalFreePathLaw T v:Measure P),f 0=0 := by
  let B := crossoverCholeskyDiagonalBridgeLaw T
  let G := crossoverCholeskyDiagonalEndpointLaw T v
  let A : Set P := {f | f 0=0}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (continuous_eval_const (0:unitInterval)).measurable measurable_const
  let S (f : P) := (1/2:ℝ) • f
  have hS : Measurable S := ((continuous_id:Continuous (id:P→P)).const_smul (1/2:ℝ)).measurable
  have hB : ∀ᵐ f ∂(B:Measure P),f 0=0 := by
    change ∀ᵐ f ∂((crossoverBrownianBridgePathLaw T:Measure P).map S),f 0=0
    apply (ae_map_iff hS.aemeasurable hA).mpr
    filter_upwards [ae_crossoverBrownianBridgePathLaw_eval_zero hT] with f hf
    change (1/2:ℝ)*f 0=0
    simp [hf]
  rw [crossoverCholeskyDiagonalFreePathLaw_eq_bridge_plus_endpoint hT v,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  apply (ae_map_iff continuous_openBulkPathFromEndpoint.measurable.aemeasurable hA).mpr
  apply (Measure.ae_prod_iff_ae_ae (continuous_openBulkPathFromEndpoint.measurable hA)).mpr
  filter_upwards [hB] with f hf
  apply ae_of_all
  intro z
  change f 0+z*(0:ℝ)=0
  simp [hf]

set_option maxHeartbeats 6100000 in
theorem map_crossoverBrownianShearFiber_eval_zero (k : ℕ) (T : ℝ) (w : unitInterval→M[k])
    {P₀ : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P₀)) :
    P₀.map (fun f : V[k] ↦ f 0)=diracProba (0:E[k]) := by
  let e (f : V[k]) := f 0
  have he : Continuous e := continuous_eval_const (0:unitInterval)
  have hMap (m : ℕ) : (crossoverBrownianShearMeshFiberLaw k m T w).map e=diracProba (0:E[k]) := by
    let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw T)
    let a (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
    let b (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
    let W (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (a j))ᴴ
    let U := crossoverMatrixMeshLinearMap a b W
    apply ProbabilityMeasure.toMeasure_injective
    change (((Q:Measure (I[k]→P)).map U).map e)=Measure.dirac (0:E[k])
    rw [Measure.map_map he.measurable U.continuous.measurable]
    have hEq : (e ∘ U)=fun _ ↦ (0:E[k]) := by
      funext f
      ext i
      change (crossoverMatrixMeshPath a b W f 0) i=0
      have hMin (u : unitInterval) : min 0 u=0 := min_eq_left u.2.1
      simp only [crossoverMatrixMeshPath,ContinuousMap.coe_mk,PiLp.toLp_apply,
        crossoverWeightedMeshPath_apply,smul_eq_mul,hMin,
        sub_self,mul_zero,Finset.sum_const_zero]
    rw [hEq,Measure.map_const,measure_univ,one_smul]
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak he
  exact tendsto_nhds_unique h ((tendsto_const_nhds (x:=diracProba (0:E[k]))).congr fun m ↦ (hMap m).symm)

end NHBandPoisson
