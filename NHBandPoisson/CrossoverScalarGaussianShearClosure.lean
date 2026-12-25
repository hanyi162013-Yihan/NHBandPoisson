module

public import NHBandPoisson.CrossoverShearCovarianceMoments
public import NHBandPoisson.GaussianContinuousPathComparison

/-! The scalar Gaussian terminal regression leaves a pinned path
independent of the Gaussian endpoint, with its exact reconstruction. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "X" => C(unitInterval,ℝ)

set_option maxHeartbeats 4900000 in
theorem indepFun_crossoverScalarTerminalRegression_endpoint
    (μ : ProbabilityMeasure X) [IsGaussian (μ:Measure X)]
    (hMean : ∀ s : unitInterval,(∫ f : X,f s ∂(μ:Measure X))=0)
    (hEnd : crossoverPathEndpointCrossMoment μ 1≠0) :
    let K := crossoverPathEndpointCrossMoment μ
    IndepFun (crossoverTerminalRegressionPath (crossoverScalarTerminalCoefficient K))
      (fun f : X ↦ f 1) (μ:Measure X) := by
  intro K
  let t : X→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ (1:unitInterval)
  let C : X := (K 1)⁻¹ • K
  let A : X→L[ℝ]X := ContinuousLinearMap.id ℝ X-t.smulRight C
  let B : X→L[ℝ]X := t.smulRight (1:X)
  have hA (f : X) (s : unitInterval) : A f s=f s-((K 1)⁻¹*K s)*f 1 := by
    simp only [A,t,sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,C,
      ContinuousMap.evalCLM_apply,smul_eq_mul]
    ring
  have hB (f : X) (s : unitInterval) : B f s=f 1 := by
    simp only [B,t,ContinuousLinearMap.smulRight_apply,ContinuousMap.evalCLM_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  have hLp (s : unitInterval) : MemLp (fun f : X ↦ f s) 2 (μ:Measure X) :=
    ((IsGaussian.hasGaussianLaw_id (μ:=(μ:Measure X))).map_fun (ContinuousMap.evalCLM ℝ s)).memLp_two
  have h₂ : Integrable (fun f : X ↦ ‖f‖^2) (μ:Measure X) :=
    IsGaussian.memLp_two_id.integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hCov (s : unitInterval) : cov[fun f : X ↦ f s, fun f : X ↦ f 1;(μ:Measure X)]=K s := by
    unfold covariance
    rw [hMean s,hMean 1]
    simp only [sub_zero]
    exact (crossoverPathEndpointCrossMoment_apply μ h₂ s).symm
  have hI : IndepFun A B (μ:Measure X) := by
    apply indepFun_gaussian_unitIntervalPaths_of_covariance_eval_zero
    intro s r
    simp_rw [hA,hB]
    rw [covariance_fun_sub_left (hLp s) ((hLp 1).const_mul ((K 1)⁻¹*K s)) (hLp 1),
      covariance_const_mul_left,hCov s,hCov 1]
    have hK : K 1≠0 := hEnd
    field_simp [hK]
    ring
  have hi := hI.comp measurable_id (continuous_eval_const (1:unitInterval)).measurable
  have hA' : (A:X→X)=crossoverTerminalRegressionPath (crossoverScalarTerminalCoefficient K) := by
    funext f
    ext s
    rw [hA,crossoverTerminalRegressionPath_apply]
    rfl
  have hB' : (fun f : X ↦ f 1) ∘ (B:X→X)=fun f : X ↦ f 1 := funext fun f ↦ hB f 1
  simpa only [Function.id_comp,hA',hB'] using hi

theorem crossoverScalarTerminalRegression_endpoint_zero (K f : X) (hK : K 1≠0) :
    crossoverTerminalRegressionPath (crossoverScalarTerminalCoefficient K) f 1=0 := by
  apply crossoverTerminalRegressionPath_at_one
  change ((K 1)⁻¹*K 1) • ContinuousLinearMap.id ℝ ℝ=_
  rw [inv_mul_cancel₀ hK,one_smul]


theorem crossoverScalarTerminalRegression_reconstruct (K f : X) :
    crossoverTerminalRegressionPath (crossoverScalarTerminalCoefficient K) f+
      (f 1) • ((K 1)⁻¹ • K)=f := by
  ext s
  rw [ContinuousMap.add_apply,crossoverTerminalRegressionPath_apply,ContinuousMap.smul_apply,
    ContinuousMap.smul_apply]
  change f s-((K 1)⁻¹*K s)*f 1+f 1*((K 1)⁻¹*K s)=f s
  ring


set_option maxHeartbeats 4700000 in
theorem integral_crossoverScalarGaussianPath_eq_endpoint_disintegration
    (μ : ProbabilityMeasure X) [IsGaussian (μ:Measure X)]
    (hMean : ∀ s : unitInterval,(∫ f : X,f s ∂(μ:Measure X))=0)
    (hEnd : crossoverPathEndpointCrossMoment μ 1≠0) (F : X→ℂ) (hF : Measurable F) :
    let K := crossoverPathEndpointCrossMoment μ
    let C := (K 1)⁻¹ • K
    let A := crossoverTerminalRegressionPath (crossoverScalarTerminalCoefficient K)
    let E (f : X) := f 1
    (∫ f,F f ∂(μ:Measure X))=
      ∫ y : X×ℝ,F (y.1+y.2 • C) ∂((μ:Measure X).map A).prod ((μ:Measure X).map E) := by
  intro K C A E
  have hA : Measurable A :=
    (continuous_crossoverTerminalRegressionPath.comp (continuous_const.prodMk continuous_id)).measurable
  have hE : Measurable E := (continuous_eval_const (1:unitInterval)).measurable
  have hR : Continuous (fun y : X×ℝ ↦ y.1+y.2 • C) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hI : (μ:Measure X).map (fun f ↦ (A f,E f))=
      ((μ:Measure X).map A).prod ((μ:Measure X).map E) :=
    (indepFun_crossoverScalarTerminalRegression_endpoint μ hMean hEnd).map_prod_eq_prod_map_map
      hA.aemeasurable hE.aemeasurable
  rw [← hI]
  calc
    _ = ∫ f,F (A f+E f • C) ∂(μ:Measure X) :=
      integral_congr_ae (ae_of_all _ fun f ↦ congrArg F
        (crossoverScalarTerminalRegression_reconstruct K f).symm)
    _ = _ := (integral_map (hA.prodMk hE).aemeasurable
      (hF.comp hR.measurable).aestronglyMeasurable).symm

end NHBandPoisson
