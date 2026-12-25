module

public import NHBandPoisson.CrossoverMatrixShearMeshClosure

/-! The free shear driver has Brownian covariance, since the independent
linear endpoint cancels the bridge covariance correction. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem covariance_crossoverBrownianBridge_eval {T : ℝ} (hT : 0≤T)
    (s t : unitInterval) :
    cov[fun f : P ↦ f s,fun f ↦ f t;(crossoverBrownianBridgePathLaw T:Measure P)] =
      T*unitIntervalBridgeCovarianceKernel s t := by
  let u : Fin 2→unitInterval := ![s,t]
  let G (f : P) := WithLp.toLp 2 (fun i ↦ f (u i))
  have hG : Measurable G := (PiLp.continuous_toLp 2 _).measurable.comp
    (continuous_pi fun i ↦ continuous_eval_const (u i)).measurable
  obtain ⟨hPos,hMap⟩ := hasCrossoverBrownianBridgeMarginals_pathLaw hT 1 u
  change ((crossoverBrownianBridgePathLaw T:Measure P).map G)=_ at hMap
  let X (x : EuclideanSpace ℝ (Fin 2)) := x 0
  let Y (x : EuclideanSpace ℝ (Fin 2)) := x 1
  have hX : Continuous X := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous
  have hY : Continuous Y := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous
  have h := covariance_eval_multivariateGaussian (μ:=(0:EuclideanSpace ℝ (Fin 2))) hPos 0 1
  change covariance X Y _ = crossoverBridgeCovariance T u 0 1 at h
  rw [← hMap,covariance_map_fun hX.measurable.aestronglyMeasurable
    hY.measurable.aestronglyMeasurable hG.aemeasurable] at h
  exact h

theorem memLp_crossoverBrownianFreeDriver_eval (T : ℝ) (s : unitInterval) :
    MemLp (fun f : P ↦ f s) 2 (crossoverBrownianFreeDriverLaw T:Measure P) := by
  let _ := isGaussian_crossoverBrownianFreeDriverLaw T
  let e : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ s
  exact (IsGaussian.memLp_two_id (μ:=(crossoverBrownianFreeDriverLaw T:Measure P))).continuousLinearMap_comp e

theorem integral_crossoverBrownianBridge_eval {T : ℝ} (hT : 0≤T) (s : unitInterval) :
    (∫ f : P, f s ∂(crossoverBrownianBridgePathLaw T:Measure P))=0 := by
  let u : Fin 1→unitInterval := fun _ ↦ s
  let G (f : P) := WithLp.toLp 2 (fun i ↦ f (u i))
  let e : EuclideanSpace ℝ (Fin 1)→L[ℝ]ℝ := EuclideanSpace.proj 0
  have hG : Measurable G := (PiLp.continuous_toLp 2 _).measurable.comp
    (continuous_pi fun i ↦ continuous_eval_const (u i)).measurable
  obtain ⟨_,hMap⟩ := hasCrossoverBrownianBridgeMarginals_pathLaw hT 0 u
  change ((crossoverBrownianBridgePathLaw T:Measure P).map G)=_ at hMap
  have hI : Integrable (id:EuclideanSpace ℝ (Fin 1)→EuclideanSpace ℝ (Fin 1))
      (multivariateGaussian 0 (crossoverBridgeCovariance T u)) := IsGaussian.integrable_id
  change (∫ f : P, e (G f) ∂(crossoverBrownianBridgePathLaw T:Measure P))=0
  rw [← integral_map hG.aemeasurable e.continuous.aestronglyMeasurable,hMap]
  change (∫ x,e (id x) ∂multivariateGaussian 0 (crossoverBridgeCovariance T u))=0
  rw [e.integral_comp_comm hI]
  simp

theorem integral_crossoverBrownianFreeDriver_eval {T : ℝ} (hT : 0≤T) (s : unitInterval) :
    (∫ f : P, f s ∂(crossoverBrownianFreeDriverLaw T:Measure P))=0 := by
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let ν := gaussianReal 0 T.toNNReal
  let X (f : P) := f s
  let E (z : ℝ) := (s:ℝ)*z
  let G := openBulkPathFromEndpoint
  let e : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ s
  let _ : IsGaussian μ := isGaussian_crossoverBrownianBridgePathLaw T
  have hX : MemLp X 2 μ := (IsGaussian.memLp_two_id (μ:=μ)).continuousLinearMap_comp e
  have hE : MemLp E 2 ν := (IsGaussian.memLp_two_id (μ:=ν)).const_mul _
  have hMap : (crossoverBrownianFreeDriverLaw T:Measure P)=(μ.prod ν).map G := by
    unfold crossoverBrownianFreeDriverLaw
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  have hEval (p : P×ℝ) : X (G p)=X p.1+E p.2 := by
    change p.1 s+p.2*(s:ℝ)=p.1 s+(s:ℝ)*p.2
    rw [mul_comm p.2]
  change (∫ f,X f ∂(crossoverBrownianFreeDriverLaw T:Measure P))=0
  have hM : Measurable G := continuous_openBulkPathFromEndpoint.measurable
  have hXm : Continuous X := e.continuous
  rw [hMap,integral_map hM.aemeasurable hXm.aestronglyMeasurable]
  change (∫ p,X (G p) ∂(μ.prod ν))=0
  simp_rw [hEval]
  rw [integral_add ((hX.comp_fst ν).integrable (by norm_num))
      ((hE.comp_snd μ).integrable (by norm_num)),
    integral_fun_fst X,integral_fun_snd E,probReal_univ,probReal_univ,one_smul,one_smul]
  change (∫ f : P,f s ∂μ)+(∫ z : ℝ,(s:ℝ)*z ∂ν)=0
  rw [integral_crossoverBrownianBridge_eval hT,integral_const_mul,integral_id_gaussianReal]
  ring

theorem covariance_crossoverBrownianFreeDriver_eval {T : ℝ} (hT : 0≤T)
    (s t : unitInterval) :
    cov[fun f : P ↦ f s,fun f ↦ f t;(crossoverBrownianFreeDriverLaw T:Measure P)] =
      T*min (s:ℝ) (t:ℝ) := by
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let ν := gaussianReal 0 T.toNNReal
  let G := openBulkPathFromEndpoint
  let X (u : unitInterval) (f : P) := f u
  let B (u : unitInterval) (p : P×ℝ) := X u p.1
  let E (u : unitInterval) (p : P×ℝ) := (u:ℝ)*p.2
  let _ : IsGaussian μ := isGaussian_crossoverBrownianBridgePathLaw T
  have hX (u : unitInterval) : MemLp (X u) 2 μ := by
    let e : P→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ u
    exact (IsGaussian.memLp_two_id (μ:=μ)).continuousLinearMap_comp e
  have hI : MemLp (id:ℝ→ℝ) 2 ν := IsGaussian.memLp_two_id
  have hB (u : unitInterval) : MemLp (B u) 2 (μ.prod ν) := (hX u).comp_fst _
  have hE (u : unitInterval) : MemLp (E u) 2 (μ.prod ν) := (hI.comp_snd μ).const_mul _
  have hMap : (crossoverBrownianFreeDriverLaw T:Measure P)=(μ.prod ν).map G := by
    unfold crossoverBrownianFreeDriverLaw
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  have hEval (u : unitInterval) (p : P×ℝ) : X u (G p)=B u p+E u p := by
    change p.1 u+p.2*(u:ℝ)=p.1 u+(u:ℝ)*p.2
    rw [mul_comm p.2]
  have hBridge : covariance (B s) (B t) (μ.prod ν)=covariance (X s) (X t) μ := by
    change covariance (X s ∘ Prod.fst) (X t ∘ Prod.fst) _ = _
    rw [← covariance_map _ _ measurable_fst.aemeasurable,Measure.map_fst_prod,
      measure_univ,one_smul]
    all_goals exact (ContinuousMap.measurable_eval _).aestronglyMeasurable
  have hEnd : covariance (E s) (E t) (μ.prod ν)=(s:ℝ)*(t:ℝ)*T := by
    let Y (u : unitInterval) := fun z : ℝ ↦ (u:ℝ)*z
    change covariance (Y s ∘ Prod.snd) (Y t ∘ Prod.snd) _ = _
    have hCov : covariance (Y s) (Y t) ((μ.prod ν).map Prod.snd) =
        covariance (Y s ∘ Prod.snd) (Y t ∘ Prod.snd) (μ.prod ν) :=
      covariance_map ((continuous_const.mul continuous_id : Continuous (Y s)).measurable.aestronglyMeasurable)
        ((continuous_const.mul continuous_id : Continuous (Y t)).measurable.aestronglyMeasurable)
        measurable_snd.aemeasurable
    rw [← hCov,Measure.map_snd_prod,measure_univ,one_smul]
    change covariance (fun z ↦ (s:ℝ)*id z) (fun z ↦ (t:ℝ)*id z) ν=_
    rw [covariance_const_mul_left,covariance_const_mul_right,covariance_self hI.aemeasurable,
      variance_id_gaussianReal,Real.coe_toNNReal _ hT]
    ring
  have hCross (u v : unitInterval) : covariance (B u) (E v) (μ.prod ν)=0 := by
    change covariance (B u) (fun p ↦ (v:ℝ)*id p.2) _=_
    rw [covariance_const_mul_right,covariance_fst_snd_prod (hX u) hI,mul_zero]
  change covariance (X s) (X t) _=_
  rw [hMap,covariance_map_fun (ContinuousMap.measurable_eval _).aestronglyMeasurable
    (ContinuousMap.measurable_eval _).aestronglyMeasurable
    continuous_openBulkPathFromEndpoint.measurable.aemeasurable]
  change covariance (fun p ↦ X s (G p)) (fun p ↦ X t (G p)) _=_
  rw [show (fun p ↦ X s (G p))=B s+E s from funext (hEval s),
    show (fun p ↦ X t (G p))=B t+E t from funext (hEval t)]
  rw [covariance_add_left (hB s) (hE s) ((hB t).add (hE t)),
    covariance_add_right (hB s) (hB t) (hE t),
    covariance_add_right (hE s) (hB t) (hE t),hCross s t,
    covariance_comm (E s) (B t),hCross t s,hBridge,hEnd,
    covariance_crossoverBrownianBridge_eval hT]
  unfold unitIntervalBridgeCovarianceKernel
  ring

end NHBandPoisson
