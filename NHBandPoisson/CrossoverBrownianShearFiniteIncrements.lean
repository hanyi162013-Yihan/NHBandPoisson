module

public import NHBandPoisson.CrossoverBrownianShearIndependentIncrements
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! A finite family of disjoint weighted shear increments has the
product law of its Gaussian marginals. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])

theorem iIndepFun_crossoverBrownianShearFiber_disjoint_increments (k : ℕ) {T : ℝ} (hT : 0≤T)
    (w : unitInterval→M[k]) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    {J : Type*} [Fintype J] (s t : J→unitInterval) (hst : ∀ i,s i≤t i)
    (hDisjoint : Pairwise (fun i j ↦ t i≤s j∨t j≤s i)) :
    iIndepFun (fun i (f : V[k]) ↦ f (t i)-f (s i)) (P:Measure V[k]) := by
  let E := EuclideanSpace ℝ U[k]
  let Pm m := crossoverBrownianShearMeshFiberLaw k m T w
  let L (i : J) : V[k] →L[ℝ] E := ContinuousMap.evalCLM ℝ (t i)-ContinuousMap.evalCLM ℝ (s i)
  let F : V[k] →L[ℝ] (J→E) := ContinuousLinearMap.pi L
  have hM (μ : ProbabilityMeasure V[k]) : ∀ i,AEMeasurable (L i) (μ:Measure V[k]) :=
    fun i ↦ (L i).continuous.measurable.aemeasurable
  have hInd (m : ℕ) : iIndepFun (fun i ↦ L i) (Pm m:Measure V[k]) := by
    let a (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
    let b (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
    let B (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (a j))ᴴ
    have hab (j : Fin (m+1)) : a j≤b j := by
      change (j.val:ℝ)/(m+1:ℝ)≤(j.succ.val:ℝ)/(m+1:ℝ)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)
    let : IsGaussian (Pm m:Measure V[k]) := isGaussian_crossoverBrownianMatrixMeshLaw T a b B
    have hG : HasGaussianLaw (fun f : V[k] ↦ fun i ↦ L i f) (Pm m:Measure V[k]) :=
      (IsGaussian.hasGaussianLaw_id (μ:=(Pm m:Measure V[k]))).map_fun F
    apply hG.iIndepFun_of_covariance_strongDual
    intro i j hij A C
    have hI : IndepFun (L i) (L j) (Pm m:Measure V[k]) := by
      rcases hDisjoint hij with h | h
      · exact indepFun_crossoverBrownianMatrixMesh_disjoint_increments hT a b B hab (hst i) (hst j) h
      · exact (indepFun_crossoverBrownianMatrixMesh_disjoint_increments hT a b B hab (hst j) (hst i) h).symm
    exact (hI.comp A.continuous.measurable C.continuous.measurable).covariance_eq_zero
      (((IsGaussian.hasGaussianLaw_id (μ:=(Pm m:Measure V[k]))).map_fun (A.comp (L i))).memLp_two)
      (((IsGaussian.hasGaussianLaw_id (μ:=(Pm m:Measure V[k]))).map_fun (C.comp (L j))).memLp_two)
  have hMap (m : ℕ) : (Pm m).map F=ProbabilityMeasure.pi (fun i ↦ (Pm m).map (L i)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi]
    exact (hInd m).map_fun_eq_pi_map (hM (Pm m))
  have hF := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak F.continuous
  have hL : Tendsto (fun m i ↦ (Pm m).map (L i)) atTop (𝓝 (fun i ↦ P.map (L i))) :=
    tendsto_pi_nhds.mpr (fun i ↦
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak (L i).continuous)
  have hProd := (ProbabilityMeasure.continuous_pi.tendsto _).comp hL
  have hEq := tendsto_nhds_unique (hF.congr hMap) hProd
  apply (iIndepFun_iff_map_fun_eq_pi_map (hM P)).mpr
  change (P:Measure V[k]).map F=Measure.pi (fun i ↦ (P:Measure V[k]).map (L i))
  simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi] using
    congrArg (fun p : ProbabilityMeasure (J→E) ↦ (p:Measure (J→E))) hEq

end NHBandPoisson
