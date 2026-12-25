module

public import NHBandPoisson.CriticalRingBridgeSegment
public import NHBandPoisson.CriticalRingMassTangentLaw

/-! Replace the whole initial segment with a fresh bridge and
Gaussian height at the cut. The full bridge law is preserved. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace NHBandPoisson

local notation "Q" => quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one

def unitIntervalCappedQuotientTime (h : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun t ↦ ⟨min ((t:ℝ)/(h:ℝ)) 1,le_min (div_nonneg t.2.1 h.2.1) zero_le_one,min_le_right _ _⟩,
    ((continuous_subtype_val.div_const _).min continuous_const).subtype_mk _⟩

theorem unitIntervalCappedQuotientTime_of_le {h t : unitInterval} (h₀ : 0 < (h:ℝ))
    (ht : t ≤ h) : (unitIntervalCappedQuotientTime h t:ℝ) = (t:ℝ)/(h:ℝ) :=
  min_eq_left ((div_le_one h₀).mpr ht)

theorem unitIntervalCappedQuotientTime_of_ge {h t : unitInterval} (h₀ : 0 < (h:ℝ))
    (ht : h ≤ t) : unitIntervalCappedQuotientTime h t = 1 :=
  Subtype.ext (min_eq_right ((one_le_div h₀).mpr ht))

def criticalRingBridgeInitialLift (h : unitInterval) (p : C(unitInterval, ℝ) × ℝ) : C(unitInterval, ℝ) :=
  Real.sqrt (h:ℝ) • p.1.comp (unitIntervalCappedQuotientTime h) +
    p.2 • criticalRingBridgeRegressionDirection h

theorem continuous_criticalRingBridgeInitialLift (h : unitInterval) :
    Continuous (criticalRingBridgeInitialLift h) :=
  (((ContinuousMap.compCLM ℝ ℝ (unitIntervalCappedQuotientTime h)).continuous.comp continuous_fst).const_smul
    (Real.sqrt (h:ℝ))).add (continuous_snd.smul continuous_const)

theorem criticalRingBridgeInitialLift_reconstruct {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) (f : C(unitInterval, ℝ)) :
    criticalRingBridgeInitialLift h (criticalRingBridgeZoomResidual h f,f h) =
      criticalRingBridgeInitialPart h f := by
  ext t
  let u := unitIntervalCappedQuotientTime h t
  change Real.sqrt (h:ℝ)*criticalRingBridgeZoomResidual h f u+
    f h*criticalRingBridgeRegressionDirection h t = criticalRingBridgeInitialPart h f t
  rcases le_total t h with ht | ht
  · have hQ : (u:ℝ) = (t:ℝ)/(h:ℝ) := unitIntervalCappedQuotientTime_of_le h₀ ht
    have hT : unitIntervalScaledTime h u = t := by
      apply Subtype.ext
      change (h:ℝ)*(u:ℝ) = t
      rw [hQ]
      field_simp [h₀.ne']
    rw [criticalRingBridgeInitialPart_left h₀ h₁ f t ht,criticalRingBridgeZoomResidual_apply h₀ h₁,
      hT,criticalRingBridgeRegressionDirection_left h₀ h₁ t ht,← hQ]
    field_simp [(Real.sqrt_pos.mpr h₀).ne']
    ring
  · have hT : u = 1 := unitIntervalCappedQuotientTime_of_ge h₀ ht
    rw [hT,criticalRingBridgeZoomResidual_at_one h₀ h₁,mul_zero,zero_add,
      criticalRingBridgeInitialPart_right h f t ht]

def criticalRingBridgeCutHeight (h : unitInterval) (z : ℝ) : ℝ :=
  Real.sqrt (h:ℝ)*criticalRingBridgeLocalScale h*z

theorem continuous_criticalRingBridgeCutHeight (h : unitInterval) : Continuous (criticalRingBridgeCutHeight h) :=
  continuous_id.const_mul _

theorem map_criticalRingBridgeCutHeight {h : unitInterval} (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1) :
    (gaussianReal 0 1).map (criticalRingBridgeCutHeight h) =
      (Q : Measure C(unitInterval, ℝ)).map (fun f ↦ f h) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let ν := gaussianReal 0 1
  let E (f : C(unitInterval, ℝ)) := f h
  let Z := criticalRingBridgeCutHeight h
  let T := criticalRingBridgeRefresh h
  have hE : Measurable E := (continuous_eval_const h).measurable
  have hT := (continuous_criticalRingBridgeRefresh h).measurable
  have hZ := (continuous_criticalRingBridgeCutHeight h).measurable
  have hRead : E ∘ T = Z ∘ Prod.snd := funext fun p ↦ criticalRingBridgeRefresh_eval_at_lag h₀ h₁ p
  change ν.map Z = μ.map E
  have hRefresh : (μ.prod ν).map T = μ := map_criticalRingBridgeRefresh h₀ h₁
  rw [← hRefresh,Measure.map_map hE hT,hRead,
    ← Measure.map_map hZ measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]

theorem indepFun_criticalRingBridgeZoomResidual_cutHeight {h : unitInterval}
    (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1) :
    IndepFun (criticalRingBridgeZoomResidual h) (fun f : C(unitInterval, ℝ) ↦ f h)
      (Q : Measure C(unitInterval, ℝ)) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  let E : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ h
  have hM : (∫ f, E f ∂μ) = 0 := integral_criticalRingReferenceBridge_eval_zero h
  have hVar : 0 < variance (fun f ↦ E f) μ := by
    change 0 < variance (fun f : C(unitInterval, ℝ) ↦ f h) (Q : Measure C(unitInterval, ℝ))
    rw [variance_criticalRingReferenceBridge_eval]
    positivity [sub_pos.mpr h₁]
  let L := (Real.sqrt (h:ℝ))⁻¹ • ContinuousMap.compCLM ℝ ℝ (unitIntervalScaledTime h)
  have h := (gaussianScalarCoordinateResidual_indep μ E hM hVar).comp
    L.continuous.measurable measurable_id
  exact h

def criticalRingBridgeFreshInitialPart (h : unitInterval) (p : C(unitInterval, ℝ) × ℝ) :
    C(unitInterval, ℝ) :=
  criticalRingBridgeInitialLift h (p.1,criticalRingBridgeCutHeight h p.2)

theorem continuous_criticalRingBridgeFreshInitialPart (h : unitInterval) :
    Continuous (criticalRingBridgeFreshInitialPart h) :=
  (continuous_criticalRingBridgeInitialLift h).comp
    (continuous_fst.prodMk ((continuous_criticalRingBridgeCutHeight h).comp continuous_snd))

theorem map_criticalRingBridgeFreshInitialPart {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) :
    ((Q : Measure C(unitInterval, ℝ)).prod (gaussianReal 0 1)).map (criticalRingBridgeFreshInitialPart h) =
      (Q : Measure C(unitInterval, ℝ)).map (criticalRingBridgeInitialPart h) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let ν := gaussianReal 0 1
  let Z := criticalRingBridgeCutHeight h
  let D := criticalRingBridgeZoomResidual h
  let B := criticalRingBridgeInitialLift h
  let E (f : C(unitInterval, ℝ)) := f h
  have hD : Measurable D := D.continuous.measurable
  have hE : Measurable E := (continuous_eval_const h).measurable
  have hB : Measurable B := (continuous_criticalRingBridgeInitialLift h).measurable
  have hZ : Measurable Z := (continuous_criticalRingBridgeCutHeight h).measurable
  have hM : μ.map D = μ := congrArg ProbabilityMeasure.toMeasure (map_criticalRingBridgeZoomResidual h₀ h₁)
  have hH : ν.map Z = μ.map E := map_criticalRingBridgeCutHeight h₀ h₁
  have hPair := (indepFun_criticalRingBridgeZoomResidual_cutHeight h₀ h₁).map_prod_eq_prod_map_map
    hD.aemeasurable hE.aemeasurable
  change μ.map (fun f ↦ (D f,E f)) = (μ.map D).prod (μ.map E) at hPair
  have hProd : (μ.map D).prod (μ.map E) = μ.prod (ν.map Z) := by rw [hM,← hH]
  change (μ.prod ν).map (B ∘ Prod.map id Z) = μ.map (criticalRingBridgeInitialPart h)
  rw [← Measure.map_map hB (measurable_id.prodMap hZ),← Measure.map_prod_map μ ν measurable_id hZ,
    Measure.map_id,← hProd,← hPair,Measure.map_map hB (hD.prodMk hE)]
  exact Measure.map_congr (ae_of_all _ fun f ↦ criticalRingBridgeInitialLift_reconstruct h₀ h₁ f)

def criticalRingBridgeSegmentRefresh (h : unitInterval)
    (p : C(unitInterval, ℝ) × (C(unitInterval, ℝ) × ℝ)) : C(unitInterval, ℝ) :=
  criticalRingBridgeRetained h p.1+criticalRingBridgeFreshInitialPart h p.2

theorem continuous_criticalRingBridgeSegmentRefresh (h : unitInterval) :
    Continuous (criticalRingBridgeSegmentRefresh h) :=
  ((criticalRingBridgeRetained h).continuous.comp continuous_fst).add
    ((continuous_criticalRingBridgeFreshInitialPart h).comp continuous_snd)

theorem map_criticalRingBridgeSegmentRefresh {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) :
    let μ := (Q : Measure C(unitInterval, ℝ))
    (μ.prod (μ.prod (gaussianReal 0 1))).map (criticalRingBridgeSegmentRefresh h) = μ := by
  intro μ
  let ν := μ.prod (gaussianReal 0 1)
  let K := criticalRingBridgeRetained h
  let L := criticalRingBridgeInitialPart h
  let B := criticalRingBridgeFreshInitialPart h
  let A (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) := p.1+p.2
  have hK : Measurable K := K.continuous.measurable
  have hL : Measurable L := L.continuous.measurable
  have hB : Measurable B := (continuous_criticalRingBridgeFreshInitialPart h).measurable
  have hA : Measurable A := (continuous_fst.add continuous_snd).measurable
  have hPair := (indepFun_criticalRingBridgeRetained_initialPart h₀ h₁).map_prod_eq_prod_map_map
    hK.aemeasurable hL.aemeasurable
  have hM : ν.map B = μ.map L := map_criticalRingBridgeFreshInitialPart h₀ h₁
  change (μ.prod ν).map (A ∘ Prod.map K B) = μ
  rw [← Measure.map_map hA (hK.prodMap hB),← Measure.map_prod_map μ ν hK hB,
    hM,← hPair,Measure.map_map hA (hK.prodMk hL)]
  have hEq : A ∘ (fun f ↦ (K f,L f)) = id := by
    funext f
    change K f+(f-K f) = f
    abel
  rw [hEq,Measure.map_id]

theorem criticalRingBridgeSegmentRefresh_scaled_eval {h : unitInterval}
    (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1) (t : unitInterval)
    (p : C(unitInterval, ℝ) × (C(unitInterval, ℝ) × ℝ)) :
    criticalRingBridgeSegmentRefresh h p (unitIntervalScaledTime h t) =
      Real.sqrt (h:ℝ)*(p.2.1 t+(t:ℝ)*(criticalRingBridgeLocalScale h*p.2.2)) := by
  let u := unitIntervalScaledTime h t
  have hu : u ≤ h := unitIntervalScaledTime_le h t
  have hT : unitIntervalCappedQuotientTime h u = t := by
    apply Subtype.ext
    rw [unitIntervalCappedQuotientTime_of_le h₀ hu]
    change (h:ℝ)*(t:ℝ)/(h:ℝ) = t
    field_simp [h₀.ne']
  have hG : criticalRingBridgeRegressionDirection h u = (t:ℝ) := by
    rw [criticalRingBridgeRegressionDirection_left h₀ h₁ u hu]
    change (h:ℝ)*(t:ℝ)/(h:ℝ) = t
    field_simp [h₀.ne']
  change criticalRingBridgeRetained h p.1 u+
    (Real.sqrt (h:ℝ)*p.2.1 (unitIntervalCappedQuotientTime h u)+
      criticalRingBridgeCutHeight h p.2.2 * criticalRingBridgeRegressionDirection h u) = _
  rw [criticalRingBridgeRetained_left h₀ h₁ p.1 u hu,zero_add,hT,hG]
  unfold criticalRingBridgeCutHeight
  ring

end NHBandPoisson
