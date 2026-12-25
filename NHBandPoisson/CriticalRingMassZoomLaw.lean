module

public import NHBandPoisson.CriticalRingBridgeSegmentLimits

/-! As the lag shrinks, the full normalized exponential mass profile
and its rescaled initial segment converge jointly. The local process
is an independent Brownian motion multiplied by the base mass. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "Q" => quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one

def criticalRingBridgeLocalNoise : ProbabilityMeasure (C(unitInterval, ℝ) × ℝ) :=
  (Q).prod standardRealGaussianProbability

def criticalRingMassZoomPath (h : unitInterval) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  (Real.sqrt (h:ℝ))⁻¹ • (f.comp (unitIntervalScaledTime h)-ContinuousMap.const unitInterval (f 0))

theorem continuous_criticalRingMassZoomPath (h : unitInterval) :
    Continuous (criticalRingMassZoomPath h) := by
  let E : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
    (Real.sqrt (h:ℝ))⁻¹ • ((ContinuousMap.compCLM ℝ ℝ (unitIntervalScaledTime h))-
      (ContinuousLinearMap.const ℝ unitInterval).comp (ContinuousMap.evalCLM ℝ (0:unitInterval)))
  exact E.continuous

def criticalRingMassZoomLimit (a : ℝ) (p : C(unitInterval, ℝ) × (C(unitInterval, ℝ) × ℝ)) :
    C(unitInterval, ℝ) :=
  (a*p.1 0) • criticalRingBridgeLocalMotion 0 p.2

theorem continuous_criticalRingMassZoomLimit (a : ℝ) : Continuous (criticalRingMassZoomLimit a) :=
  (((continuous_eval_const (0:unitInterval)).comp continuous_fst).const_mul a).smul
    ((continuous_criticalRingBridgeLocalMotion 0).comp continuous_snd)

def expSubOneQuotient : C(ℝ, ℝ) :=
  ⟨Function.update (fun v : ℝ ↦ (Real.exp v-1)/v) 0 1, by
    rw [continuous_iff_continuousAt]
    intro v
    rcases eq_or_ne v 0 with rfl | h
    · exact continuousAt_exp_sub_one_quotient
    · exact (continuousAt_update_of_ne h).mpr
        ((Real.continuous_exp.continuousAt.sub continuousAt_const).div continuousAt_id h)⟩

@[simp] theorem expSubOneQuotient_zero : expSubOneQuotient 0 = 1 := Function.update_self ..

theorem criticalRingMassZoomPath_refresh_eq {h : unitInterval} (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1)
    (a : ℝ) (p : C(unitInterval, ℝ) × (C(unitInterval, ℝ) × ℝ)) (hp : p.2.1 0 = 0) :
    let F := unitIntervalNormalizedExponentialPath a (criticalRingBridgeSegmentRefresh h p)
    let D := a • criticalRingBridgeLocalMotion h p.2
    criticalRingMassZoomPath h F = (F 0) • (D*(expSubOneQuotient.comp (Real.sqrt (h:ℝ) • D))) := by
  intro F D
  let f := criticalRingBridgeSegmentRefresh h p
  let s := Real.sqrt (h:ℝ)
  have hf : f 0 = 0 := by
    have hZ : unitIntervalScaledTime h 0 = 0 := Subtype.ext (by change (h:ℝ)*0 = 0; ring)
    have h := criticalRingBridgeSegmentRefresh_scaled_eval h₀ h₁ 0 p
    rw [hZ,hp] at h
    change f 0 = _ at h
    norm_num at h
    exact h
  have hE (t : unitInterval) : F (unitIntervalScaledTime h t)-F 0 = F 0*(Real.exp (s*D t)-1) := by
    have hScaled := criticalRingBridgeSegmentRefresh_scaled_eval h₀ h₁ t p
    have ht : a*f (unitIntervalScaledTime h t) = s*D t := by
      change a*criticalRingBridgeSegmentRefresh h p (unitIntervalScaledTime h t) = _
      rw [hScaled]
      change a*(s*(p.2.1 t+(t:ℝ)*(criticalRingBridgeLocalScale h*p.2.2))) =
        s*(a*(p.2.1 t+(criticalRingBridgeLocalScale h*p.2.2)*(t:ℝ)))
      ring
    change unitIntervalNormalizedExponentialPath a f (unitIntervalScaledTime h t)-
      unitIntervalNormalizedExponentialPath a f 0 = _
    unfold unitIntervalNormalizedExponentialPath
    simp only [ContinuousMap.smul_apply,smul_eq_mul,exponentialPath_apply,hf,mul_zero,Real.exp_zero,ht]
    unfold F
    change _ = unitIntervalNormalizedExponentialPath a f 0*(Real.exp (s*D t)-1)
    unfold unitIntervalNormalizedExponentialPath
    simp only [ContinuousMap.smul_apply,smul_eq_mul,exponentialPath_apply,hf,mul_zero,Real.exp_zero]
    ring
  ext t
  change s⁻¹*(F (unitIntervalScaledTime h t)-F 0) =
    F 0*(D t*expSubOneQuotient (s*D t))
  rw [hE,exp_sub_one_factor (s*D t)]
  change s⁻¹*(F 0*((s*D t)*expSubOneQuotient (s*D t))) = _
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr h₀).ne'
  field_simp [hs]

theorem tendsto_criticalRingMassZoomPath_refresh (a : ℝ) (h : ℕ → unitInterval)
    (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1) (hT : Tendsto h atTop (𝓝 0))
    (p : C(unitInterval, ℝ) × (C(unitInterval, ℝ) × ℝ)) (hPin : p.1 0 = 0) (hPin' : p.2.1 0 = 0) :
    let G := unitIntervalNormalizedExponentialPath a
    Tendsto (fun n ↦ criticalRingMassZoomPath (h n) (G (criticalRingBridgeSegmentRefresh (h n) p))) atTop
      (𝓝 (criticalRingMassZoomLimit a (G p.1,p.2))) := by
  intro G
  let F (n : ℕ) := G (criticalRingBridgeSegmentRefresh (h n) p)
  let D (n : ℕ) := a • criticalRingBridgeLocalMotion (h n) p.2
  let D₀ := a • criticalRingBridgeLocalMotion 0 p.2
  have hF : Tendsto F atTop (𝓝 (G p.1)) :=
    (continuous_unitIntervalNormalizedExponentialPath a).continuousAt.tendsto.comp
      (tendsto_criticalRingBridgeSegmentRefresh h h₀ h₁ hT p hPin)
  have hEval : Tendsto (fun n ↦ F n 0) atTop (𝓝 (G p.1 0)) :=
    (continuous_eval_const (0:unitInterval)).continuousAt.tendsto.comp hF
  have hD : Tendsto D atTop (𝓝 D₀) := (tendsto_criticalRingBridgeLocalMotion h hT p.2).const_smul a
  have hS : Tendsto (fun n ↦ Real.sqrt (h n:ℝ)) atTop (𝓝 0) := by
    have h' : Tendsto (fun n ↦ (h n:ℝ)) atTop (𝓝 0) :=
      continuous_subtype_val.continuousAt.tendsto.comp hT
    simpa only [Real.sqrt_zero] using h'.sqrt
  have hInput : Tendsto (fun n ↦ Real.sqrt (h n:ℝ) • D n) atTop (𝓝 (0:C(unitInterval, ℝ))) := by
    simpa only [zero_smul] using hS.smul hD
  have hExp := (expSubOneQuotient.continuous_postcomp (X := unitInterval)).continuousAt.tendsto.comp hInput
  have hOne : expSubOneQuotient.comp (0:C(unitInterval, ℝ)) = 1 := by
    ext t
    exact expSubOneQuotient_zero
  rw [hOne] at hExp
  have h := hEval.smul (hD.mul hExp)
  rw [mul_one] at h
  have hLim : (G p.1 0 : ℝ) • D₀ = criticalRingMassZoomLimit a (G p.1,p.2) := by
    unfold D₀ criticalRingMassZoomLimit
    rw [smul_smul,mul_comm (G p.1 0)]
  rw [hLim] at h
  exact h.congr fun n ↦ (criticalRingMassZoomPath_refresh_eq (h₀ n) (h₁ n) a p hPin').symm

theorem tendsto_criticalRingMassZoomPath_normalizedBridge
    (a : ℝ) (h : ℕ → unitInterval)
    (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1)
    (hT : Tendsto h atTop (𝓝 0)) :
    let P := (Q).map (unitIntervalNormalizedExponentialPath a)
    Tendsto (fun n ↦ P.map (fun f ↦ (f,criticalRingMassZoomPath (h n) f))) atTop
      (𝓝 ((P.prod criticalRingBridgeLocalNoise).map (fun p ↦ (p.1,criticalRingMassZoomLimit a p)))) := by
  intro P
  let μ : Measure C(unitInterval, ℝ) := Q
  let ν := (criticalRingBridgeLocalNoise : Measure (C(unitInterval, ℝ) × ℝ))
  let G := unitIntervalNormalizedExponentialPath a
  let T (n : ℕ) := criticalRingBridgeSegmentRefresh (h n)
  let A (n : ℕ) (f : C(unitInterval, ℝ)) := (f,criticalRingMassZoomPath (h n) f)
  let B (p : C(unitInterval, ℝ) × (C(unitInterval, ℝ) × ℝ)) := (p.1,criticalRingMassZoomLimit a p)
  let S (n : ℕ) := A n ∘ G ∘ T n
  let V := B ∘ Prod.map G id
  have hG := continuous_unitIntervalNormalizedExponentialPath a
  have hA (n : ℕ) : Continuous (A n) := continuous_id.prodMk (continuous_criticalRingMassZoomPath _)
  have hB : Continuous B := continuous_fst.prodMk (continuous_criticalRingMassZoomLimit a)
  have hS (n : ℕ) : Measurable (S n) :=
    ((hA n).comp (hG.comp (continuous_criticalRingBridgeSegmentRefresh _))).measurable
  have hV : Measurable V := hB.measurable.comp (hG.measurable.prodMap measurable_id)
  let Z : Set C(unitInterval, ℝ) := {f | f 0 = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun (continuous_eval_const (0:unitInterval)).measurable measurable_const
  have hPin : ∀ᵐ f ∂μ, f ∈ Z := ae_criticalRingReferenceBridge_at_zero
  have hPin' : ∀ᵐ q ∂ν, q.1 ∈ Z := by
    have h : ν.map Prod.fst = μ := by
      change (μ.prod (gaussianReal 0 1)).map Prod.fst = μ
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact (ae_map_iff measurable_fst.aemeasurable hZ).mp (h.symm ▸ hPin)
  have hPins : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Z ∧ p.2.1 ∈ Z := by
    apply (Measure.ae_prod_iff_ae_ae ((hZ.preimage measurable_fst).inter
      (hZ.preimage (measurable_fst.comp measurable_snd)))).mpr
    filter_upwards [hPin] with f hf
    exact hPin'.mono fun _ hg ↦ ⟨hf,hg⟩
  have hAS : ∀ᵐ p ∂μ.prod ν, Tendsto (fun n ↦ S n p) atTop (𝓝 (V p)) := by
    filter_upwards [hPins] with p hp
    have h := (hG.tendsto p.1).comp (tendsto_criticalRingBridgeSegmentRefresh h h₀ h₁ hT p hp.1)
    exact h.prodMk_nhds (tendsto_criticalRingMassZoomPath_refresh a _ h₀ h₁ hT p hp.1 hp.2)
  have hL := tendsto_observationLaw_of_ae_tendsto (μ.prod ν) hS hV hAS
  have hMap : observationLaw (μ.prod ν) hV = (P.prod criticalRingBridgeLocalNoise).map B := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.prod ν).map V = ((μ.map G).prod ν).map B
    rw [show V = B ∘ Prod.map G id from rfl,← Measure.map_map hB.measurable
      (hG.measurable.prodMap measurable_id),← Measure.map_prod_map μ ν hG.measurable measurable_id,Measure.map_id]
  rw [hMap] at hL
  refine hL.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (μ.prod ν).map (S n) = (μ.map G).map (A n)
  have hM : (μ.prod ν).map (T n) = μ := map_criticalRingBridgeSegmentRefresh (h₀ n) (h₁ n)
  rw [show S n = (A n ∘ G) ∘ T n from rfl,← Measure.map_map ((hA n).comp hG).measurable
    (continuous_criticalRingBridgeSegmentRefresh (h n)).measurable,
    hM,Measure.map_map (hA n).measurable hG.measurable]

theorem tendsto_criticalRingMassZoomPath_of_ac
    (a : ℝ) (h : ℕ → unitInterval)
    (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1)
    (hT : Tendsto h atTop (𝓝 0)) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((Q).map (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    Tendsto (fun n ↦ R.map (fun f ↦ (f,criticalRingMassZoomPath (h n) f))) atTop
      (𝓝 ((R.prod criticalRingBridgeLocalNoise).map (fun p ↦ (p.1,criticalRingMassZoomLimit a p)))) :=
  tendsto_graphLaw_of_absolutelyContinuous hAC criticalRingBridgeLocalNoise
    (fun n ↦ (continuous_criticalRingMassZoomPath (h n)).measurable)
    (continuous_criticalRingMassZoomLimit a).measurable
    (tendsto_criticalRingMassZoomPath_normalizedBridge a h h₀ h₁ hT)

end NHBandPoisson
