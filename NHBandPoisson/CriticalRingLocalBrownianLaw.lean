module

public import NHBandPoisson.CriticalRingMassZoomLaw

/-! The independent process in the local limit is a centered
Brownian motion of variance rate 3/2. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "Q" => quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one

def criticalRingLocalBrownianLaw : ProbabilityMeasure C(unitInterval, ℝ) :=
  criticalRingBridgeLocalNoise.map (criticalRingBridgeLocalMotion 0)

theorem isGaussian_criticalRingLocalBrownianLaw :
    IsGaussian (criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ)) := by
  let X := C(unitInterval, ℝ)
  let μ : Measure X := Q
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  let ν := gaussianReal 0 1
  let _ : IsGaussian ν := by unfold ν; infer_instance
  let T : X × ℝ →L[ℝ] X :=
    ContinuousLinearMap.fst ℝ X ℝ +
      (criticalRingBridgeLocalScale 0 • ContinuousLinearMap.snd ℝ X ℝ).smulRight unitIntervalTime
  change IsGaussian ((μ.prod ν).map T)
  infer_instance

theorem ae_criticalRingLocalBrownianLaw_at_zero :
    ∀ᵐ f ∂(criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ)), f 0 = 0 := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let ν := gaussianReal 0 1
  let B := criticalRingBridgeLocalMotion 0
  have hB : Measurable B := (continuous_criticalRingBridgeLocalMotion 0).measurable
  let S : Set C(unitInterval, ℝ) := {f | f 0 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_eval_const (0:unitInterval)).measurable measurable_const
  change ∀ᵐ f ∂(μ.prod ν).map B, f ∈ S
  apply (ae_map_iff hB.aemeasurable hS).mpr
  apply (Measure.ae_prod_iff_ae_ae (hS.preimage hB)).mpr
  filter_upwards [ae_criticalRingReferenceBridge_at_zero] with f hf
  apply ae_of_all
  intro z
  change f 0+(criticalRingBridgeLocalScale 0*z)*0 = 0
  rw [hf,mul_zero,add_zero]

theorem integral_criticalRingLocalBrownianLaw_eval_zero (t : unitInterval) :
    (∫ f, f t ∂(criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ))) = 0 := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let ν := gaussianReal 0 1
  let B := criticalRingBridgeLocalMotion 0
  let b := criticalRingBridgeLocalScale 0*(t:ℝ)
  have hB : Measurable B := (continuous_criticalRingBridgeLocalMotion 0).measurable
  change (∫ f, f t ∂(μ.prod ν).map B) = 0
  rw [integral_map hB.aemeasurable (continuous_eval_const t).measurable.aestronglyMeasurable]
  have hRead (p : C(unitInterval, ℝ) × ℝ) : B p t = p.1 t+b*p.2 := by
    change p.1 t+(criticalRingBridgeLocalScale 0*p.2)*(t:ℝ) = _
    unfold b
    ring
  simp_rw [hRead]
  have hI : Integrable (fun f : C(unitInterval, ℝ) ↦ f t) μ := by
    let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
    exact ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
      (ContinuousMap.evalCLM ℝ t : C(unitInterval, ℝ) →L[ℝ] ℝ)).integrable
  have hz : Integrable (fun z : ℝ ↦ z) ν :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  rw [integral_add (hI.comp_fst ν) ((hz.comp_snd μ).const_mul b),integral_const_mul,
    integral_fun_fst (μ := μ) (ν := ν) (fun f : C(unitInterval, ℝ) ↦ f t),
    integral_fun_snd (μ := μ) (ν := ν) (fun z : ℝ ↦ z),integral_criticalRingReferenceBridge_eval_zero,
    integral_id_gaussianReal,smul_zero,smul_zero,mul_zero,add_zero]

theorem covariance_criticalRingLocalBrownianLaw_eval (s t : unitInterval) :
    cov[fun f ↦ f s,fun f ↦ f t;(criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ))] =
      (3/2)*min (s:ℝ) (t:ℝ) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let ν := gaussianReal 0 1
  let νP := μ.prod ν
  let B := criticalRingBridgeLocalMotion 0
  let X (u : unitInterval) (f : C(unitInterval, ℝ)) := f u
  let x (u : unitInterval) (p : C(unitInterval, ℝ) × ℝ) := X u p.1
  let y (p : C(unitInterval, ℝ) × ℝ) := p.2
  let b (u : unitInterval) := criticalRingBridgeLocalScale 0*(u:ℝ)
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  have hB : Measurable B := (continuous_criticalRingBridgeLocalMotion 0).measurable
  have hX (u : unitInterval) : MemLp (X u) 2 μ := ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
    (ContinuousMap.evalCLM ℝ u : C(unitInterval, ℝ) →L[ℝ] ℝ)).memLp_two
  have hY : MemLp (id : ℝ → ℝ) 2 ν := memLp_id_gaussianReal 2
  have hx (u : unitInterval) : MemLp (x u) 2 νP := (hX u).comp_fst ν
  have hy : MemLp y 2 νP := hY.comp_snd μ
  have hXY (u : unitInterval) : cov[x u,y;νP] = 0 := covariance_fst_snd_prod (hX u) hY
  have hYX (u : unitInterval) : cov[y,x u;νP] = 0 := (covariance_comm _ _).trans (hXY u)
  have hFst : νP.map Prod.fst = μ := by rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hSnd : νP.map Prod.snd = ν := by rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hXX : cov[x s,x t;νP] = (3/2)*unitIntervalBridgeCovarianceKernel (s:ℝ) (t:ℝ) := by
    have hA (u : unitInterval) : AEStronglyMeasurable (X u) (νP.map Prod.fst) :=
      hFst.symm ▸ (hX u).aestronglyMeasurable
    rw [← covariance_map_fun (hA s) (hA t) measurable_fst.aemeasurable,hFst]
    exact covariance_criticalRingReferenceBridge_eval s t
  have hYY : cov[y,y;νP] = 1 := by
    have hA : AEStronglyMeasurable (id : ℝ → ℝ) (νP.map Prod.snd) := measurable_id.aestronglyMeasurable
    change cov[fun p ↦ id p.2,fun p ↦ id p.2;νP] = 1
    rw [← covariance_map_fun hA hA measurable_snd.aemeasurable,hSnd,
      covariance_self measurable_id.aemeasurable,variance_id_gaussianReal]
    rfl
  change cov[fun f ↦ f s,fun f ↦ f t;νP.map B] = _
  rw [covariance_map_fun (continuous_eval_const s).measurable.aestronglyMeasurable
    (continuous_eval_const t).measurable.aestronglyMeasurable hB.aemeasurable]
  have hRead (u : unitInterval) (p : C(unitInterval, ℝ) × ℝ) : B p u = x u p+b u*y p := by
    change p.1 u+(criticalRingBridgeLocalScale 0*p.2)*(u:ℝ) = _
    unfold x X b y
    ring
  change cov[fun p ↦ B p s,fun p ↦ B p t;νP] = _
  simp_rw [hRead]
  change cov[x s+(fun p ↦ b s*y p),x t+(fun p ↦ b t*y p);νP] = _
  have hL : MemLp (x t+(fun p ↦ b t*y p)) 2 νP := (hx t).add (hy.const_mul _)
  rw [covariance_add_left (hx s) (hy.const_mul (b s)) hL,
    covariance_const_mul_left,
    covariance_add_right (hx s) (hx t) (hy.const_mul (b t)),
    covariance_add_right hy (hx t) (hy.const_mul (b t))]
  simp only [covariance_const_mul_right,hXX,hXY,hYX,hYY,mul_zero,add_zero,mul_one,zero_add]
  have hQ : (criticalRingBridgeLocalScale 0)^2 = (3/2:ℝ) := by
    unfold criticalRingBridgeLocalScale
    norm_num only [show ((0:unitInterval):ℝ) = 0 from rfl,sub_zero,mul_one]
    exact Real.sq_sqrt (by norm_num)
  unfold b unitIntervalBridgeCovarianceKernel
  nlinarith only [congrArg (fun v : ℝ ↦ v*(s:ℝ)*(t:ℝ)) hQ]

def criticalRingMassBrownianZoomReadout (a : ℝ) (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) × C(unitInterval, ℝ) :=
  (p.1,(a*p.1 0) • p.2)

theorem continuous_criticalRingMassBrownianZoomReadout (a : ℝ) :
    Continuous (criticalRingMassBrownianZoomReadout a) :=
  continuous_fst.prodMk ((((continuous_eval_const (0:unitInterval)).comp continuous_fst).const_mul a).smul
    continuous_snd)

theorem tendsto_criticalRingMassBrownianZoom_of_ac
    (a : ℝ) (h : ℕ → unitInterval)
    (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1)
    (hT : Tendsto h atTop (𝓝 0)) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((Q).map (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    Tendsto (fun n ↦ R.map (fun f ↦ (f,criticalRingMassZoomPath (h n) f))) atTop
      (𝓝 ((R.prod criticalRingLocalBrownianLaw).map (criticalRingMassBrownianZoomReadout a))) := by
  have h := tendsto_criticalRingMassZoomPath_of_ac a h h₀ h₁ hT hAC
  convert h using 2
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (R : Measure C(unitInterval, ℝ))
  let ν := (criticalRingBridgeLocalNoise : Measure (C(unitInterval, ℝ) × ℝ))
  let S := criticalRingBridgeLocalMotion 0
  let F := criticalRingMassBrownianZoomReadout a
  have hS := (continuous_criticalRingBridgeLocalMotion 0).measurable
  have hF := (continuous_criticalRingMassBrownianZoomReadout a).measurable
  change (μ.prod (ν.map S)).map F = (μ.prod ν).map (F ∘ Prod.map id S)
  rw [← Measure.map_map hF (measurable_id.prodMap hS),← Measure.map_prod_map μ ν measurable_id hS,Measure.map_id]

end NHBandPoisson
