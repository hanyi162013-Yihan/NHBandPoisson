module

public import NHBandPoisson.CriticalRingBridgeRefresh
public import NHBandPoisson.CriticalRingExpectedMassProfileLimit
public import NHBandPoisson.WeakCommonMarginalTilt
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Short mass increments, jointly with the entire path, converge to a
fresh Gaussian multiplied by the mass at the base point. Absolute
continuity transfers the joint limit to every critical profile limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "Q" => quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
def standardRealGaussianProbability : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1,inferInstance⟩

def criticalRingMassRescaledIncrement (h : unitInterval) (f : C(unitInterval, ℝ)) : ℝ :=
  (f h-f 0)/Real.sqrt (h:ℝ)

theorem continuous_criticalRingMassRescaledIncrement (h : unitInterval) :
    Continuous (criticalRingMassRescaledIncrement h) :=
  ((continuous_eval_const h).sub (continuous_eval_const (0:unitInterval))).div_const _

def criticalRingMassTangent (a : ℝ) (p : C(unitInterval, ℝ) × ℝ) : ℝ :=
  p.1 0*(a*(Real.sqrt (3/2)*p.2))

theorem continuous_criticalRingMassTangent (a : ℝ) : Continuous (criticalRingMassTangent a) :=
  ((continuous_eval_const (0:unitInterval)).comp continuous_fst).mul
    ((continuous_snd.const_mul (Real.sqrt (3/2))).const_mul a)

theorem tendsto_criticalRingBridgeRefresh {h : ℕ → unitInterval}
    (hT : Tendsto h atTop (𝓝 0)) (p : C(unitInterval, ℝ) × ℝ) (hp : p.1 0 = 0) :
    Tendsto (fun n ↦ criticalRingBridgeRefresh (h n) p) atTop (𝓝 p.1) := by
  have hR : Tendsto (fun n ↦ (h n:ℝ)) atTop (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto.comp hT
  have hS : Tendsto (fun n ↦ criticalRingBridgeLocalScale (h n)) atTop (𝓝 (Real.sqrt (3/2))) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hR
    rw [sub_zero] at ht
    simpa only [criticalRingBridgeLocalScale,mul_one] using (ht.const_mul (3/2:ℝ)).sqrt
  have hS₀ : Tendsto (fun n ↦ Real.sqrt (h n:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hR.sqrt
  have hE := p.1.continuous.continuousAt.tendsto.comp hT
  rw [hp] at hE
  let e (n : ℕ) := Real.sqrt (h n:ℝ)*criticalRingBridgeLocalScale (h n)*p.2-p.1 (h n)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,zero_mul,sub_zero,Function.comp_apply] using ((hS₀.mul hS).mul_const p.2).sub hE
  have hNorm : Tendsto (fun n ↦ e n • criticalRingBridgeRegressionDirection (h n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [norm_zero] using he.norm)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_criticalRingBridgeRegressionDirection_le_one _)
  simpa only [criticalRingBridgeRefresh,e,add_zero] using
    (tendsto_const_nhds (x := p.1)).add hNorm

theorem exp_sub_one_factor (u : ℝ) :
    Real.exp u-1 = u*(Function.update (fun v : ℝ ↦ (Real.exp v-1)/v) 0 1 u) := by
  by_cases h : u = 0
  · simp [h]
  · rw [Function.update_of_ne h]
    field_simp

theorem continuousAt_exp_sub_one_quotient :
    ContinuousAt (Function.update (fun v : ℝ ↦ (Real.exp v-1)/v) 0 1) 0 := by
  simpa only [Real.exp_zero,sub_zero] using (Real.hasDerivAt_exp 0).continuousAt_div

private theorem criticalRingMassRescaledIncrement_refresh {h : unitInterval}
    (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1) (a : ℝ)
    (p : C(unitInterval, ℝ) × ℝ) (hp : p.1 0 = 0) :
    let f := criticalRingBridgeRefresh h p
    let g := unitIntervalNormalizedExponentialPath a f
    let d := a*(criticalRingBridgeLocalScale h*p.2)
    criticalRingMassRescaledIncrement h g =
      g 0*(d*(Function.update (fun v : ℝ ↦ (Real.exp v-1)/v) 0 1 (d*Real.sqrt (h:ℝ)))) := by
  intro f g d
  have hf₀ : f 0 = 0 := (criticalRingBridgeRefresh_eval_zero _ _).trans hp
  have hf₁ : a*f h = d*Real.sqrt (h:ℝ) := by
    change a*criticalRingBridgeRefresh h p h = _
    rw [criticalRingBridgeRefresh_eval_at_lag h₀ h₁]
    unfold d
    ring
  have hG : g h-g 0 = g 0*(Real.exp (d*Real.sqrt (h:ℝ))-1) := by
    unfold g unitIntervalNormalizedExponentialPath
    simp only [ContinuousMap.smul_apply,smul_eq_mul,exponentialPath_apply,hf₀,mul_zero,Real.exp_zero,hf₁]
    ring
  unfold criticalRingMassRescaledIncrement
  rw [hG,exp_sub_one_factor]
  field_simp [(Real.sqrt_pos.mpr h₀).ne']

theorem tendsto_criticalRingMassRescaledIncrement_normalizedBridge
    (a : ℝ) (h : ℕ → unitInterval)
    (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1)
    (hT : Tendsto h atTop (𝓝 0)) :
    let P := (Q).map (unitIntervalNormalizedExponentialPath a)
    Tendsto (fun n ↦ P.map (fun f ↦ (f,criticalRingMassRescaledIncrement (h n) f))) atTop
      (𝓝 ((P.prod standardRealGaussianProbability).map (fun p ↦ (p.1,criticalRingMassTangent a p)))) := by
  intro P
  let μ : Measure C(unitInterval, ℝ) := Q
  let ν := gaussianReal 0 1
  let G := unitIntervalNormalizedExponentialPath a
  let T (n : ℕ) := criticalRingBridgeRefresh (h n)
  let A (n : ℕ) (f : C(unitInterval, ℝ)) := (f,criticalRingMassRescaledIncrement (h n) f)
  let B (p : C(unitInterval, ℝ) × ℝ) := (p.1,criticalRingMassTangent a p)
  let S (n : ℕ) := A n ∘ G ∘ T n
  let V := B ∘ Prod.map G (id : ℝ → ℝ)
  have hG := continuous_unitIntervalNormalizedExponentialPath a
  have hA (n : ℕ) : Continuous (A n) := continuous_id.prodMk (continuous_criticalRingMassRescaledIncrement _)
  have hB : Continuous B := continuous_fst.prodMk (continuous_criticalRingMassTangent a)
  have hS (n : ℕ) : Measurable (S n) :=
    ((hA n).comp (hG.comp (continuous_criticalRingBridgeRefresh _))).measurable
  have hV : Measurable V := hB.measurable.comp (hG.measurable.prodMap measurable_id)
  have hp : ∀ᵐ p ∂μ.prod ν, p.1 0 = 0 := by
    have h := ae_criticalRingReferenceBridge_at_zero
    have he : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod,measure_univ,one_smul]
    have h' : ∀ᵐ f : C(unitInterval, ℝ) ∂(μ.prod ν).map Prod.fst, f 0 = 0 := he.symm ▸ h
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (continuous_eval_const _).measurable measurable_const)).mp h'
  have hAS : ∀ᵐ p ∂μ.prod ν, Tendsto (fun n ↦ S n p) atTop (𝓝 (V p)) := by
    filter_upwards [hp] with p hp'
    let f₀ := G p.1
    have hP : Tendsto (fun n ↦ G (T n p)) atTop (𝓝 f₀) := by
      apply (hG.tendsto p.1).comp
      exact tendsto_criticalRingBridgeRefresh hT p hp'
    have hEval := (continuous_eval_const (0:unitInterval)).continuousAt.tendsto.comp hP
    have hR : Tendsto (fun n ↦ (h n:ℝ)) atTop (𝓝 0) :=
      continuous_subtype_val.continuousAt.tendsto.comp hT
    have hS₀ : Tendsto (fun n ↦ Real.sqrt (h n:ℝ)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hR.sqrt
    have hS₁ : Tendsto (fun n ↦ criticalRingBridgeLocalScale (h n)) atTop (𝓝 (Real.sqrt (3/2))) := by
      simpa only [criticalRingBridgeLocalScale,sub_zero,mul_one] using
        (((tendsto_const_nhds (x := (1:ℝ))).sub hR).const_mul (3/2:ℝ)).sqrt
    let d (n : ℕ) := a*(criticalRingBridgeLocalScale (h n)*p.2)
    let d₀ := a*(Real.sqrt (3/2)*p.2)
    have hD : Tendsto d atTop (𝓝 d₀) := (hS₁.mul_const p.2).const_mul a
    have hSmall : Tendsto (fun n ↦ d n*Real.sqrt (h n:ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hD.mul hS₀
    have hQuot := continuousAt_exp_sub_one_quotient.tendsto.comp hSmall
    rw [Function.update_self] at hQuot
    have hInc : Tendsto (fun n ↦ criticalRingMassRescaledIncrement (h n) (G (T n p)))
        atTop (𝓝 (f₀ 0*d₀)) := by
      have h := hEval.mul (hD.mul hQuot)
      rw [mul_one] at h
      exact h.congr (fun n ↦ (criticalRingMassRescaledIncrement_refresh (h₀ n) (h₁ n) a p hp').symm)
    exact hP.prodMk_nhds hInc
  have hL := tendsto_observationLaw_of_ae_tendsto (μ.prod ν) hS hV hAS
  have hMap : observationLaw (μ.prod ν) hV = (P.prod standardRealGaussianProbability).map B := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.prod ν).map V = ((μ.map G).prod ν).map B
    rw [show V = B ∘ Prod.map G id from rfl,← Measure.map_map hB.measurable
      (hG.measurable.prodMap measurable_id),← Measure.map_prod_map μ ν hG.measurable measurable_id,Measure.map_id]
  rw [hMap] at hL
  refine hL.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (μ.prod ν).map (S n) = (μ.map G).map (A n)
  rw [show S n = (A n ∘ G) ∘ T n from rfl,← Measure.map_map ((hA n).comp hG).measurable
    (continuous_criticalRingBridgeRefresh (h n)).measurable,
    map_criticalRingBridgeRefresh (h₀ n) (h₁ n),Measure.map_map (hA n).measurable hG.measurable]

theorem tendsto_criticalRingMassRescaledIncrement_of_ac
    (a : ℝ) (h : ℕ → unitInterval)
    (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1)
    (hT : Tendsto h atTop (𝓝 0)) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((Q).map (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    Tendsto (fun n ↦ R.map (fun f ↦ (f,criticalRingMassRescaledIncrement (h n) f))) atTop
      (𝓝 ((R.prod standardRealGaussianProbability).map (fun p ↦ (p.1,criticalRingMassTangent a p)))) :=
  tendsto_graphLaw_of_absolutelyContinuous hAC standardRealGaussianProbability
    (fun n ↦ (continuous_criticalRingMassRescaledIncrement (h n)).measurable)
    (continuous_criticalRingMassTangent a).measurable
    (tendsto_criticalRingMassRescaledIncrement_normalizedBridge a h h₀ h₁ hT)

end NHBandPoisson
