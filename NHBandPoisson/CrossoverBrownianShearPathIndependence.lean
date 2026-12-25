module

public import NHBandPoisson.CrossoverBrownianShearIndependentIncrements
public import NHBandPoisson.GaussianContinuousPathComparison

/-! For a fixed weight path, the two shear paths of increments on
disjoint time intervals are independent as continuous random paths. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

theorem indepFun_gaussian_unitIntervalPaths_of_indepFun_eval (μ : Measure X) [IsGaussian μ]
    (A B : X→L[ℝ] C(unitInterval,E))
    (h : ∀ s t : unitInterval, IndepFun (fun x ↦ A x s) (fun x ↦ B x t) μ) : IndepFun A B μ := by
  let U (s : unitInterval) (x : X) := A x s
  let V (t : unitInterval) (x : X) := B x t
  let U' (s : unitInterval) := (ContinuousMap.evalCLM ℝ s).comp A
  let V' (t : unitInterval) := (ContinuousMap.evalCLM ℝ t).comp B
  have hG : IsGaussianProcess (Sum.elim U V) μ := by
    constructor
    intro I
    let H (i : unitInterval⊕unitInterval) : X→L[ℝ] E := Sum.elim U' V' i
    let L : X→L[ℝ] (I→E) := ContinuousLinearMap.pi fun i ↦ H i
    apply ((IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun L).congr
    exact ae_of_all _ fun x ↦ funext fun ⟨i,_⟩ ↦ by cases i <;> rfl
  have hI := hG.indepFun_of_covariance_strongDual
    (fun s ↦ (U' s).continuous.measurable.aemeasurable) (fun t ↦ (V' t).continuous.measurable.aemeasurable)
    (fun s t L R ↦ ((h s t).comp L.continuous.measurable R.continuous.measurable).covariance_eq_zero
      (((IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (L.comp (U' s))).memLp_two)
      (((IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (R.comp (V' t))).memLp_two))
  have hMap (D : X→C(unitInterval,E)) : (inferInstance : MeasurableSpace C(unitInterval,E)).comap D=
      (inferInstance : MeasurableSpace (unitInterval→E)).comap (fun x t ↦ D x t) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def]
  unfold IndepFun Kernel.IndepFun at hI ⊢
  rw [hMap A,hMap B]
  exact hI

def crossoverRebasedIntervalPath (s : unitInterval) (φ : C(unitInterval,unitInterval)) :
    C(unitInterval,E)→L[ℝ]C(unitInterval,E) :=
  ContinuousMap.compCLM ℝ E φ-ContinuousMap.compCLM ℝ E (ContinuousMap.const unitInterval s)

theorem indepFun_crossoverBrownianShearFiber_disjoint_paths (k : ℕ) {T : ℝ} (hT : 0≤T)
    (w : unitInterval→Matrix (Fin k) (Fin k) ℂ)
    {P : ProbabilityMeasure C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    (s u : unitInterval) (φ ψ : C(unitInterval,unitInterval))
    (hφ : ∀ t,s≤φ t ∧ φ t≤u) (hψ : ∀ t,u≤ψ t) :
    IndepFun (crossoverRebasedIntervalPath s φ) (crossoverRebasedIntervalPath u ψ)
      (P:Measure C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))) := by
  let V := C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
  let F : V→L[ℝ]V := crossoverRebasedIntervalPath s φ
  let G : V→L[ℝ]V := crossoverRebasedIntervalPath u ψ
  let J (x : V) := (F x,G x)
  let Pm m := crossoverBrownianShearMeshFiberLaw k m T w
  have hInd (m : ℕ) : IndepFun F G (Pm m:Measure V) := by
    let a (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
    let b (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
    let W (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (a j))ᴴ
    have hab (j : Fin (m+1)) : a j≤b j := by
      change (j.val:ℝ)/(m+1:ℝ)≤(j.succ.val:ℝ)/(m+1:ℝ)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)
    let : IsGaussian (Pm m:Measure V) := isGaussian_crossoverBrownianMatrixMeshLaw T a b W
    apply indepFun_gaussian_unitIntervalPaths_of_indepFun_eval (Pm m:Measure V) F G
    intro r t
    exact indepFun_crossoverBrownianMatrixMesh_disjoint_increments hT a b W hab
      (hφ r).1 (hψ t) (hφ r).2
  have hMap (m : ℕ) : (Pm m).map J=((Pm m).map F).prod ((Pm m).map G) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    exact (hInd m).map_prod_eq_prod_map_map F.continuous.measurable.aemeasurable G.continuous.measurable.aemeasurable
  have hFL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak F.continuous
  have hGL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak G.continuous
  have hPL := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hFL.prodMk_nhds hGL)
  have hJL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak (F.continuous.prodMk G.continuous)
  have hEq := tendsto_nhds_unique (hJL.congr hMap) hPL
  apply (indepFun_iff_map_prod_eq_prod_map_map F.continuous.measurable.aemeasurable G.continuous.measurable.aemeasurable).mpr
  simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
    congrArg (fun p : ProbabilityMeasure (V×V) ↦ (p:Measure (V×V))) hEq

end NHBandPoisson
