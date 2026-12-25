module

public import NHBandPoisson.CriticalRingMassTangentLaw
public import NHBandPoisson.CriticalRingCircleMassReflection
public import NHBandPoisson.CircleMassCovarianceFourierSeries

/-! Translation and reflection give a two-sided local Gaussian
limit at any deterministic site of a critical ring profile. -/

@[expose] public noncomputable section

open AddCircle Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def circleMassRescaledIncrement (t : UnitAddCircle) (h : ℝ) (f : C(UnitAddCircle, ℝ)) : ℝ :=
  (f (t+(h:UnitAddCircle))-f t)/Real.sqrt |h|

theorem continuous_circleMassRescaledIncrement (t : UnitAddCircle) (h : ℝ) :
    Continuous (circleMassRescaledIncrement t h) :=
  ((continuous_eval_const (t+(h:UnitAddCircle))).sub (continuous_eval_const t)).div_const _

def circleMassTangent (a : ℝ) (t : UnitAddCircle) (p : C(UnitAddCircle, ℝ) × ℝ) : ℝ :=
  p.1 t*(a*(Real.sqrt (3/2)*p.2))

theorem continuous_circleMassTangent (a : ℝ) (t : UnitAddCircle) : Continuous (circleMassTangent a t) :=
  ((continuous_eval_const t).comp continuous_fst).mul
    ((continuous_snd.const_mul (Real.sqrt (3/2))).const_mul a)

def circleMassRescaledIncrementJointLaw (P : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (t : UnitAddCircle) (h : ℝ) : ProbabilityMeasure (C(UnitAddCircle, ℝ) × ℝ) :=
  P.map (fun f ↦ (f,circleMassRescaledIncrement t h f))

def circleMassTangentJointLaw (P : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (a : ℝ) (t : UnitAddCircle) : ProbabilityMeasure (C(UnitAddCircle, ℝ) × ℝ) :=
  (P.prod standardRealGaussianProbability).map (fun p ↦ (p.1,circleMassTangent a t p))

theorem tendsto_circleMassRescaledIncrementJointLaw_at_zero_nhdsGT
    (a : ℝ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
        (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    Tendsto (circleMassRescaledIncrementJointLaw (R.map ringPeriodicPath) 0) (𝓝[>] (0:ℝ))
      (𝓝 (circleMassTangentJointLaw (R.map ringPeriodicPath) a 0)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro u hu
  have hu₀ := (tendsto_nhdsWithin_iff.mp hu).1
  have hSmall : ∀ᶠ n in atTop, 0 < u n ∧ u n < 1 :=
    (tendsto_nhdsWithin_iff.mp hu).2.and (hu₀.eventually (Iio_mem_nhds zero_lt_one))
  let h (n : ℕ) : unitInterval := if hn : 0 < u n ∧ u n < 1 then
    ⟨u n,hn.1.le,hn.2.le⟩ else ⟨1/2,by norm_num,by norm_num⟩
  have hVal : (fun n ↦ (h n:ℝ)) =ᶠ[atTop] u :=
    hSmall.mono fun n hn ↦ by simp [h,hn]
  have hPos (n : ℕ) : 0 < (h n:ℝ) := by
    by_cases hn : 0 < u n ∧ u n < 1
    · simpa only [h,dite_eq_left hn] using hn.1
    · norm_num [h,hn]
  have hOne (n : ℕ) : (h n:ℝ) < 1 := by
    by_cases hn : 0 < u n ∧ u n < 1
    · simpa only [h,dite_eq_left hn] using hn.2
    · norm_num [h,hn]
  have hT : Tendsto h atTop (𝓝 0) := tendsto_subtype_rng.mpr (hu₀.congr' hVal.symm)
  let F := Prod.map ringPeriodicPath (id : ℝ → ℝ)
  let μ := (R : Measure C(unitInterval, ℝ))
  let ν := (standardRealGaussianProbability : Measure ℝ)
  have hF : Continuous F := continuous_ringPeriodicPath.prodMap continuous_id
  have hP := continuous_ringPeriodicPath.measurable
  have hLimit := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp
    (tendsto_criticalRingMassRescaledIncrement_of_ac a h hPos hOne hT hAC)
  have hm : (((R.prod standardRealGaussianProbability).map
      (fun p ↦ (p.1,criticalRingMassTangent a p))).map F) =
        circleMassTangentJointLaw (R.map ringPeriodicPath) a 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    let B (p : C(UnitAddCircle, ℝ) × ℝ) := (p.1,circleMassTangent a 0 p)
    have hB : Measurable B := (continuous_fst.prodMk (continuous_circleMassTangent a 0)).measurable
    change ((μ.prod ν).map (fun p ↦ (p.1,criticalRingMassTangent a p))).map F =
      ((μ.map ringPeriodicPath).prod ν).map B
    have hProd := Measure.map_prod_map μ ν hP (measurable_id (α := ℝ))
    rw [Measure.map_id] at hProd
    rw [Measure.map_map hF.measurable
      (continuous_fst.prodMk (continuous_criticalRingMassTangent a)).measurable,
      hProd,Measure.map_map hB (hP.prodMap measurable_id)]
    apply Measure.map_congr
    have hM : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod,measure_univ,one_smul]
    have he : ∀ᵐ f ∂(μ.prod ν).map Prod.fst, f 1 = f 0 := hM.symm ▸ hLoop
    have hLoop' := (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (continuous_eval_const (1:unitInterval)).measurable
        (continuous_eval_const (0:unitInterval)).measurable)).mp he
    filter_upwards [hLoop'] with p hp
    have h₀ := ringPeriodicPath_apply_coe_of_loop p.1 hp (0:unitInterval)
    rw [show (((0:unitInterval):ℝ):UnitAddCircle) = (0:UnitAddCircle) by change ((0:ℝ):UnitAddCircle) = 0; exact AddCircle.coe_zero (1:ℝ)] at h₀
    change (ringPeriodicPath p.1,p.1 0*(a*(Real.sqrt (3/2)*p.2))) =
      (ringPeriodicPath p.1,ringPeriodicPath p.1 0*(a*(Real.sqrt (3/2)*p.2)))
    rw [h₀]
  rw [hm] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [hSmall,hVal] with n hn hv
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ.map (fun f ↦ (f,criticalRingMassRescaledIncrement (h n) f))).map F) =
    (μ.map ringPeriodicPath).map (fun g ↦ (g,circleMassRescaledIncrement 0 (u n) g))
  have hA : Measurable (fun f : C(unitInterval, ℝ) ↦ (f,criticalRingMassRescaledIncrement (h n) f)) :=
    (continuous_id.prodMk (continuous_criticalRingMassRescaledIncrement _)).measurable
  have hB : Measurable (fun g : C(UnitAddCircle, ℝ) ↦ (g,circleMassRescaledIncrement 0 (u n) g)) :=
    (continuous_id.prodMk (continuous_circleMassRescaledIncrement 0 _)).measurable
  rw [Measure.map_map hF.measurable hA,Measure.map_map hB hP]
  apply Measure.map_congr
  filter_upwards [hLoop] with f hf
  have h₀ := ringPeriodicPath_apply_coe_of_loop f hf (0:unitInterval)
  have hj := ringPeriodicPath_apply_coe_of_loop f hf (h n)
  rw [show (((0:unitInterval):ℝ):UnitAddCircle) = (0:UnitAddCircle) by change ((0:ℝ):UnitAddCircle) = 0; exact AddCircle.coe_zero (1:ℝ)] at h₀
  change (ringPeriodicPath f,(f (h n)-f 0)/Real.sqrt (h n:ℝ)) =
    (ringPeriodicPath f,(ringPeriodicPath f (0+(u n:UnitAddCircle))-ringPeriodicPath f 0)/Real.sqrt |u n|)
  rw [zero_add,hv,abs_of_pos hn.1,h₀,← hv,hj]

theorem tendsto_circleMassRescaledIncrementJointLaw_at_zero_nhdsNE
    (a : ℝ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
        (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)))
    (hReflect : (R.map ringPeriodicPath).map circleMassReflect = R.map ringPeriodicPath) :
    Tendsto (circleMassRescaledIncrementJointLaw (R.map ringPeriodicPath) 0) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassTangentJointLaw (R.map ringPeriodicPath) a 0)) := by
  let P := R.map ringPeriodicPath
  let F := Prod.map circleMassReflect (id : ℝ → ℝ)
  let μ := (P : Measure C(UnitAddCircle, ℝ))
  let ν := (standardRealGaussianProbability : Measure ℝ)
  have hF : Continuous F := continuous_circleMassReflect.prodMap continuous_id
  have hP := continuous_circleMassReflect.measurable
  have hRight := tendsto_circleMassRescaledIncrementJointLaw_at_zero_nhdsGT a hLoop hAC
  have hMeas : μ.map circleMassReflect = μ := congrArg ProbabilityMeasure.toMeasure hReflect
  have hm (h : ℝ) : (circleMassRescaledIncrementJointLaw P 0 h).map F =
      circleMassRescaledIncrementJointLaw P 0 (-h) := by
    apply ProbabilityMeasure.toMeasure_injective
    have hA (x : ℝ) : Measurable (fun f : C(UnitAddCircle, ℝ) ↦ (f,circleMassRescaledIncrement 0 x f)) :=
      (continuous_id.prodMk (continuous_circleMassRescaledIncrement 0 x)).measurable
    change (μ.map (fun f ↦ (f,circleMassRescaledIncrement 0 h f))).map F =
      μ.map (fun f ↦ (f,circleMassRescaledIncrement 0 (-h) f))
    nth_rw 2 [← hMeas]
    rw [Measure.map_map hF.measurable (hA h),Measure.map_map (hA (-h)) hP]
    congr 1
    funext f
    simp only [Function.comp_apply,F,Prod.map_apply,id_eq,circleMassRescaledIncrement,zero_add,abs_neg,
      circleMassReflect,ContinuousMap.comp_apply,ContinuousMap.coe_mk,← AddCircle.coe_neg,neg_neg,neg_zero]
  have hTarget : (circleMassTangentJointLaw P a 0).map F = circleMassTangentJointLaw P a 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    let B (p : C(UnitAddCircle, ℝ) × ℝ) := (p.1,circleMassTangent a 0 p)
    have hB := (continuous_fst.prodMk (continuous_circleMassTangent a 0)).measurable
    change ((μ.prod ν).map B).map F = (μ.prod ν).map B
    have hProd := (Measure.map_prod_map μ ν hP (measurable_id (α := ℝ))).symm
    rw [hMeas,Measure.map_id] at hProd
    nth_rw 2 [← hProd]
    rw [Measure.map_map hF.measurable hB,Measure.map_map hB hF.measurable]
    congr 1
    funext p
    change (circleMassReflect p.1,p.1 0*(a*(Real.sqrt (3/2)*p.2))) =
      (circleMassReflect p.1,p.1 (-0)*(a*(Real.sqrt (3/2)*p.2)))
    rw [neg_zero]
  have hMap := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp hRight
  rw [hTarget] at hMap
  have hNeg : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Iio (0:ℝ)) (a := (0:ℝ))] with t ht
    exact neg_pos.mpr ht
  have hLeft := (hMap.congr hm).comp hNeg
  have hLeft' : Tendsto (circleMassRescaledIncrementJointLaw P 0) (𝓝[<] (0:ℝ))
      (𝓝 (circleMassTangentJointLaw P a 0)) := by
    refine hLeft.congr fun t ↦ ?_
    simp only [Function.comp_apply,neg_neg]
  rw [← Iio_union_Ioi,nhdsWithin_union,tendsto_sup]
  exact ⟨hLeft',hRight⟩

theorem tendsto_circleMassRescaledIncrementJointLaw_at_site_nhdsNE
    (a : ℝ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
        (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)))
    (hReflect : (R.map ringPeriodicPath).map circleMassReflect = R.map ringPeriodicPath)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath)
    (t : UnitAddCircle) :
    Tendsto (circleMassRescaledIncrementJointLaw (R.map ringPeriodicPath) t) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassTangentJointLaw (R.map ringPeriodicPath) a t)) := by
  let P := R.map ringPeriodicPath
  let F := Prod.map (circleMassTranslate (-t)) (id : ℝ → ℝ)
  let μ := (P : Measure C(UnitAddCircle, ℝ))
  let ν := (standardRealGaussianProbability : Measure ℝ)
  have hF : Continuous F := (continuous_circleMassTranslate (-t)).prodMap continuous_id
  have hS := (continuous_circleMassTranslate t).measurable
  have hMeas : μ.map (circleMassTranslate t) = μ := congrArg ProbabilityMeasure.toMeasure (hStat t)
  have hInv (f : C(UnitAddCircle, ℝ)) : circleMassTranslate (-t) (circleMassTranslate t f) = f := by
    ext u
    change f ((u+(-t))+t) = f u
    rw [add_assoc,neg_add_cancel,add_zero]
  have hm (h : ℝ) : (circleMassRescaledIncrementJointLaw P 0 h).map F =
      circleMassRescaledIncrementJointLaw P t h := by
    apply ProbabilityMeasure.toMeasure_injective
    have hA (u : UnitAddCircle) : Measurable (fun f : C(UnitAddCircle, ℝ) ↦ (f,circleMassRescaledIncrement u h f)) :=
      (continuous_id.prodMk (continuous_circleMassRescaledIncrement u h)).measurable
    change (μ.map (fun f ↦ (f,circleMassRescaledIncrement 0 h f))).map F =
      μ.map (fun f ↦ (f,circleMassRescaledIncrement t h f))
    nth_rw 1 [← hMeas]
    rw [Measure.map_map (hA 0) hS,
      Measure.map_map hF.measurable ((hA 0).comp hS)]
    congr 1
    funext f
    change (circleMassTranslate (-t) (circleMassTranslate t f),
      (f ((0+(h:UnitAddCircle))+t)-f (0+t))/Real.sqrt |h|) =
      (f,(f (t+(h:UnitAddCircle))-f t)/Real.sqrt |h|)
    rw [hInv,zero_add,zero_add,add_comm (h:UnitAddCircle) t]
  have hTarget : (circleMassTangentJointLaw P a 0).map F = circleMassTangentJointLaw P a t := by
    apply ProbabilityMeasure.toMeasure_injective
    let B (u : UnitAddCircle) (p : C(UnitAddCircle, ℝ) × ℝ) := (p.1,circleMassTangent a u p)
    have hB (u : UnitAddCircle) := (continuous_fst.prodMk (continuous_circleMassTangent a u)).measurable
    change ((μ.prod ν).map (B 0)).map F = (μ.prod ν).map (B t)
    have hProd := (Measure.map_prod_map μ ν hS (measurable_id (α := ℝ))).symm
    rw [hMeas,Measure.map_id] at hProd
    nth_rw 1 [← hProd]
    rw [Measure.map_map (hB 0) (hS.prodMap measurable_id),
      Measure.map_map hF.measurable ((hB 0).comp (hS.prodMap measurable_id))]
    congr 1
    funext p
    change (circleMassTranslate (-t) (circleMassTranslate t p.1),p.1 (0+t)*(a*(Real.sqrt (3/2)*p.2))) =
      (p.1,p.1 t*(a*(Real.sqrt (3/2)*p.2)))
    rw [hInv,zero_add]
  have h := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp
    (tendsto_circleMassRescaledIncrementJointLaw_at_zero_nhdsNE a hLoop hAC hReflect)
  rw [hTarget] at h
  exact h.congr hm

theorem tendsto_ringWindow_circleMassRescaledIncrementJointLaw_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) (ρ : ℝ)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
        (unitIntervalNormalizedExponentialPath (Real.sqrt ρ)) : Measure C(unitInterval, ℝ)))
    (t : UnitAddCircle) :
    Tendsto (circleMassRescaledIncrementJointLaw (R.map ringPeriodicPath) t) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassTangentJointLaw (R.map ringPeriodicPath) (Real.sqrt ρ) t)) :=
  tendsto_circleMassRescaledIncrementJointLaw_at_site_nhdsNE (Real.sqrt ρ)
    (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak) hAC
    (ringWindowScaledMassProbability_weakLimit_circleLaw_reflect m k hk hK left U hU hBulk hCount hWeak)
    (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak) t

theorem tendsto_ringWindow_circleMassRescaledIncrementJointLaw_of_critical_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) (t : UnitAddCircle) :
    Tendsto (circleMassRescaledIncrementJointLaw (R.map ringPeriodicPath) t) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassTangentJointLaw (R.map ringPeriodicPath) (Real.sqrt ρ) t)) := by
  obtain ⟨C,_,h⟩ := exists_comparison_ringWindowScaledMassProbability_subsequences
    m k hk hK hWidth hρ.le hRatio r hr hr' hRadius U hU hSub hCount
  obtain ⟨φ,hφ,S,hS,hAC,_,_⟩ := h left id strictMono_id
  have he : R = S := tendsto_nhds_unique (hWeak.comp hφ.tendsto_atTop) hS
  exact tendsto_ringWindow_circleMassRescaledIncrementJointLaw_of_weakLimit m k hk hK
    left U hU (Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)) hCount
    hWeak ρ (he.symm ▸ hAC) t

end NHBandPoisson
