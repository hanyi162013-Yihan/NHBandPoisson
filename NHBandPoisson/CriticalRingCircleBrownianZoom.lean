module

public import NHBandPoisson.CriticalRingPhysicalMassBrownianZoom
public import NHBandPoisson.CriticalRingCircleMassTangent

/-! Every deterministic point of the critical ring has a Brownian
short-segment limit in either direction, jointly with the full profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def unitIntervalCircleArc (t : UnitAddCircle) (h : ℝ) : C(unitInterval, UnitAddCircle) :=
  ⟨fun s ↦ t+((h*(s:ℝ):ℝ):UnitAddCircle),
    continuous_const.add ((AddCircle.continuous_mk' (1:ℝ)).comp
      (continuous_subtype_val.const_mul h))⟩

def circleMassBrownianZoomPath (t : UnitAddCircle) (h : ℝ) (f : C(UnitAddCircle, ℝ)) :
    C(unitInterval, ℝ) :=
  (Real.sqrt |h|)⁻¹ • (f.comp (unitIntervalCircleArc t h)-ContinuousMap.const unitInterval (f t))

theorem continuous_circleMassBrownianZoomPath (t : UnitAddCircle) (h : ℝ) :
    Continuous (circleMassBrownianZoomPath t h) := by
  let E : C(UnitAddCircle, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
    (Real.sqrt |h|)⁻¹ • (ContinuousMap.compCLM ℝ ℝ (unitIntervalCircleArc t h)-
      (ContinuousLinearMap.const ℝ unitInterval).comp (ContinuousMap.evalCLM ℝ t))
  exact E.continuous

def circleMassBrownianZoomReadout (a : ℝ) (t : UnitAddCircle)
    (p : C(UnitAddCircle, ℝ) × C(unitInterval, ℝ)) : C(UnitAddCircle, ℝ) × C(unitInterval, ℝ) :=
  (p.1,(a*p.1 t) • p.2)

theorem continuous_circleMassBrownianZoomReadout (a : ℝ) (t : UnitAddCircle) :
    Continuous (circleMassBrownianZoomReadout a t) :=
  continuous_fst.prodMk ((((continuous_eval_const t).comp continuous_fst).const_mul a).smul continuous_snd)

def circleMassBrownianZoomJointLaw (P : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (t : UnitAddCircle) (h : ℝ) : ProbabilityMeasure (C(UnitAddCircle, ℝ) × C(unitInterval, ℝ)) :=
  P.map (fun f ↦ (f,circleMassBrownianZoomPath t h f))

def circleMassBrownianZoomLimitLaw (P : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (a : ℝ) (t : UnitAddCircle) : ProbabilityMeasure (C(UnitAddCircle, ℝ) × C(unitInterval, ℝ)) :=
  (P.prod criticalRingLocalBrownianLaw).map (circleMassBrownianZoomReadout a t)

private theorem map_comp_probabilityMeasure {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : ProbabilityMeasure X) {f : X → Y} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

private theorem map_prod_probabilityMeasure_id_right {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : ProbabilityMeasure X) (S : ProbabilityMeasure Z) {f : X → Y} (hf : Measurable f) :
    (P.prod S).map (Prod.map f id) = (P.map f).prod S := by
  rw [← ProbabilityMeasure.map_prod_map P S hf measurable_id]
  congr 1
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id

theorem tendsto_circleMassBrownianZoom_at_zero_nhdsGT
    (a : ℝ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
        (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    Tendsto (circleMassBrownianZoomJointLaw (R.map ringPeriodicPath) 0) (𝓝[>] (0:ℝ))
      (𝓝 (circleMassBrownianZoomLimitLaw (R.map ringPeriodicPath) a 0)) := by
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
  let S := criticalRingLocalBrownianLaw
  let F := Prod.map ringPeriodicPath (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))
  let E (n : ℕ) (f : C(unitInterval, ℝ)) := (f,criticalRingMassZoomPath (h n) f)
  let E' (n : ℕ) (f : C(UnitAddCircle, ℝ)) := (f,circleMassBrownianZoomPath 0 (u n) f)
  let B := criticalRingMassBrownianZoomReadout a
  let B' := circleMassBrownianZoomReadout a 0
  have hF : Continuous F := continuous_ringPeriodicPath.prodMap continuous_id
  have hE (n : ℕ) : Measurable (E n) := (continuous_id.prodMk (continuous_criticalRingMassZoomPath _)).measurable
  have hE' (n : ℕ) : Measurable (E' n) := (continuous_id.prodMk (continuous_circleMassBrownianZoomPath _ _)).measurable
  have hR := continuous_ringPeriodicPath.measurable
  have hZero (f : C(unitInterval, ℝ)) (hf : f 1 = f 0) : ringPeriodicPath f 0 = f 0 := by
    have he := ringPeriodicPath_apply_coe_of_loop f hf (0:unitInterval)
    rw [show (((0:unitInterval):ℝ):UnitAddCircle) = 0 from AddCircle.coe_zero (1:ℝ)] at he
    exact he
  have hTarget : ((R.prod S).map B).map F = circleMassBrownianZoomLimitLaw (R.map ringPeriodicPath) a 0 := by
    change ((R.prod S).map B).map F = ((R.map ringPeriodicPath).prod S).map B'
    rw [← map_prod_probabilityMeasure_id_right R S hR,
      map_comp_probabilityMeasure _ (continuous_criticalRingMassBrownianZoomReadout a).measurable hF.measurable,
      map_comp_probabilityMeasure _ hF.measurable (continuous_circleMassBrownianZoomReadout a 0).measurable]
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_congr
    let D : Set C(unitInterval, ℝ) := {f | f 1 = f 0}
    have hD : MeasurableSet D := measurableSet_eq_fun (continuous_eval_const (1:unitInterval)).measurable
      (continuous_eval_const (0:unitInterval)).measurable
    have hLoop' : ∀ᵐ p : C(unitInterval, ℝ) × C(unitInterval, ℝ) ∂((R.prod S : ProbabilityMeasure _) : Measure _),
        p.1 ∈ D := by
      change ∀ᵐ p ∂(R : Measure C(unitInterval, ℝ)).prod (S : Measure C(unitInterval, ℝ)), p.1 ∈ D
      apply (Measure.ae_prod_iff_ae_ae (hD.preimage measurable_fst)).mpr
      exact hLoop.mono fun _ hf ↦ ae_of_all _ fun _ ↦ hf
    filter_upwards [hLoop'] with p hp
    change (ringPeriodicPath p.1,(a*p.1 0) • p.2) =
      (ringPeriodicPath p.1,(a*ringPeriodicPath p.1 0) • p.2)
    rw [hZero p.1 hp]
  have hLimit := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp
    (tendsto_criticalRingMassBrownianZoom_of_ac a h hPos hOne hT hAC)
  rw [hTarget] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [hSmall,hVal] with n hn hv
  change (R.map (E n)).map F = (R.map ringPeriodicPath).map (E' n)
  rw [map_comp_probabilityMeasure R (hE n) hF.measurable,map_comp_probabilityMeasure R hR (hE' n)]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [hLoop] with f hf
  change (ringPeriodicPath f,criticalRingMassZoomPath (h n) f) =
    (ringPeriodicPath f,circleMassBrownianZoomPath 0 (u n) (ringPeriodicPath f))
  congr 1
  ext s
  change (Real.sqrt (h n:ℝ))⁻¹*(f (unitIntervalScaledTime (h n) s)-f 0) =
    (Real.sqrt |u n|)⁻¹*(ringPeriodicPath f (0+((u n*(s:ℝ):ℝ):UnitAddCircle))-ringPeriodicPath f 0)
  rw [zero_add,← hv,abs_of_pos (hPos n),hZero f hf]
  exact congrArg (fun x : ℝ ↦ (Real.sqrt (h n:ℝ))⁻¹*(x-f 0))
    (ringPeriodicPath_apply_coe_of_loop f hf (unitIntervalScaledTime (h n) s)).symm

theorem map_circleMassBrownianZoomJointLaw_symmetry
    (P : ProbabilityMeasure C(UnitAddCircle, ℝ)) (s t : UnitAddCircle) (h r : ℝ)
    {A K : C(UnitAddCircle, ℝ) → C(UnitAddCircle, ℝ)}
    (hA : Measurable A) (hK : Measurable K) (hP : P.map A = P)
    (hInv : ∀ f, K (A f) = f)
    (hRead : ∀ f, circleMassBrownianZoomPath s h (A f) = circleMassBrownianZoomPath t r f) :
    (circleMassBrownianZoomJointLaw P s h).map (Prod.map K id) = circleMassBrownianZoomJointLaw P t r := by
  let F (u : UnitAddCircle) (v : ℝ) (f : C(UnitAddCircle, ℝ)) := (f,circleMassBrownianZoomPath u v f)
  have hF (u : UnitAddCircle) (v : ℝ) : Measurable (F u v) :=
    (continuous_id.prodMk (continuous_circleMassBrownianZoomPath u v)).measurable
  change (P.map (F s h)).map (Prod.map K id) = P.map (F t r)
  nth_rw 1 [← hP]
  rw [map_comp_probabilityMeasure P hA (hF s h),
    map_comp_probabilityMeasure P ((hF s h).comp hA) (hK.prodMap measurable_id)]
  congr 1
  funext f
  change (K (A f),circleMassBrownianZoomPath s h (A f)) = (f,circleMassBrownianZoomPath t r f)
  rw [hInv,hRead]

private theorem map_circleMassBrownianZoomLimitLaw_symmetry
    (P : ProbabilityMeasure C(UnitAddCircle, ℝ)) (a : ℝ) (t : UnitAddCircle)
    {A K : C(UnitAddCircle, ℝ) → C(UnitAddCircle, ℝ)}
    (hA : Measurable A) (hK : Measurable K) (hP : P.map A = P)
    (hInv : ∀ f, K (A f) = f) (hEval : ∀ f, A f 0 = f t) :
    (circleMassBrownianZoomLimitLaw P a 0).map (Prod.map K id) = circleMassBrownianZoomLimitLaw P a t := by
  let S := criticalRingLocalBrownianLaw
  let F := Prod.map A (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))
  let B (t : UnitAddCircle) := circleMassBrownianZoomReadout a t
  have hB (u : UnitAddCircle) := (continuous_circleMassBrownianZoomReadout a u).measurable
  have hF : Measurable F := hA.prodMap measurable_id
  have hProd : (P.prod S).map F = P.prod S := by
    rw [show F = Prod.map A id from rfl,map_prod_probabilityMeasure_id_right P S hA,hP]
  change ((P.prod S).map (B 0)).map (Prod.map K id) = (P.prod S).map (B t)
  nth_rw 1 [← hProd]
  rw [map_comp_probabilityMeasure _ hF (hB 0),
    map_comp_probabilityMeasure _ ((hB 0).comp hF) (hK.prodMap measurable_id)]
  congr 1
  funext p
  change (K (A p.1),(a*A p.1 0) • p.2) = (p.1,(a*p.1 t) • p.2)
  rw [hInv,hEval]

theorem tendsto_circleMassBrownianZoom_at_zero_nhdsNE
    (a : ℝ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
        (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)))
    (hReflect : (R.map ringPeriodicPath).map circleMassReflect = R.map ringPeriodicPath) :
    Tendsto (circleMassBrownianZoomJointLaw (R.map ringPeriodicPath) 0) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassBrownianZoomLimitLaw (R.map ringPeriodicPath) a 0)) := by
  let P := R.map ringPeriodicPath
  let F := Prod.map circleMassReflect (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))
  have hF : Continuous F := continuous_circleMassReflect.prodMap continuous_id
  have hA := continuous_circleMassReflect.measurable
  have hInv (f : C(UnitAddCircle, ℝ)) : circleMassReflect (circleMassReflect f) = f := by
    ext t
    change f (-(-t)) = f t
    rw [neg_neg]
  have hEval (f : C(UnitAddCircle, ℝ)) : circleMassReflect f 0 = f 0 := by
    change f (-0) = f 0
    rw [neg_zero]
  have hm (h : ℝ) : (circleMassBrownianZoomJointLaw P 0 h).map F =
      circleMassBrownianZoomJointLaw P 0 (-h) := by
    apply map_circleMassBrownianZoomJointLaw_symmetry P 0 0 h (-h) hA hA hReflect hInv
    intro f
    ext s
    change (Real.sqrt |h|)⁻¹*(f (-(0+((h*(s:ℝ):ℝ):UnitAddCircle)))-f (-0)) =
      (Real.sqrt |(-h)|)⁻¹*(f (0+((-h*(s:ℝ):ℝ):UnitAddCircle))-f 0)
    rw [zero_add,zero_add,neg_zero,abs_neg,neg_mul,AddCircle.coe_neg]
  have hR := tendsto_circleMassBrownianZoom_at_zero_nhdsGT a hLoop hAC
  have hM := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp hR
  rw [map_circleMassBrownianZoomLimitLaw_symmetry P a 0 hA hA hReflect hInv hEval] at hM
  have hNeg : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Iio (0:ℝ)) (a := (0:ℝ))] with t ht
    exact neg_pos.mpr ht
  have hL : Tendsto (circleMassBrownianZoomJointLaw P 0) (𝓝[<] (0:ℝ))
      (𝓝 (circleMassBrownianZoomLimitLaw P a 0)) := by
    refine ((hM.congr hm).comp hNeg).congr fun t ↦ ?_
    simp only [Function.comp_apply,neg_neg]
  rw [← Iio_union_Ioi,nhdsWithin_union,tendsto_sup]
  exact ⟨hL,hR⟩

theorem tendsto_circleMassBrownianZoom_at_site_nhdsNE
    (a : ℝ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪
      ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
        (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)))
    (hReflect : (R.map ringPeriodicPath).map circleMassReflect = R.map ringPeriodicPath)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath)
    (t : UnitAddCircle) :
    Tendsto (circleMassBrownianZoomJointLaw (R.map ringPeriodicPath) t) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassBrownianZoomLimitLaw (R.map ringPeriodicPath) a t)) := by
  let P := R.map ringPeriodicPath
  let A := circleMassTranslate t
  let K := circleMassTranslate (-t)
  let F := Prod.map K (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))
  have hA : Measurable A := (continuous_circleMassTranslate t).measurable
  have hK : Continuous K := continuous_circleMassTranslate (-t)
  have hInv (f : C(UnitAddCircle, ℝ)) : K (A f) = f := by
    ext u
    change f ((u+(-t))+t) = f u
    rw [add_assoc,neg_add_cancel,add_zero]
  have hEval (f : C(UnitAddCircle, ℝ)) : A f 0 = f t := by
    change f (0+t) = f t
    rw [zero_add]
  have hm (h : ℝ) : (circleMassBrownianZoomJointLaw P 0 h).map F =
      circleMassBrownianZoomJointLaw P t h := by
    apply map_circleMassBrownianZoomJointLaw_symmetry P 0 t h h hA hK.measurable (hStat t) hInv
    intro f
    ext s
    let u : UnitAddCircle := ((h*(s:ℝ):ℝ):UnitAddCircle)
    change (Real.sqrt |h|)⁻¹*(f ((0+u)+t)-f (0+t)) =
      (Real.sqrt |h|)⁻¹*(f (t+u)-f t)
    rw [zero_add,zero_add,add_comm u t]
  have h := (ProbabilityMeasure.continuous_map (hK.prodMap continuous_id : Continuous F)).continuousAt.tendsto.comp
    (tendsto_circleMassBrownianZoom_at_zero_nhdsNE a hLoop hAC hReflect)
  rw [map_circleMassBrownianZoomLimitLaw_symmetry P a t hA hK.measurable (hStat t) hInv hEval] at h
  exact h.congr hm

theorem tendsto_ringWindow_circleMassBrownianZoom_of_critical_weakLimit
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
    Tendsto (circleMassBrownianZoomJointLaw (R.map ringPeriodicPath) t) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassBrownianZoomLimitLaw (R.map ringPeriodicPath) (Real.sqrt ρ) t)) := by
  obtain ⟨_,_,hAC,_,_⟩ := exists_comparison_ringWindowScaledMassProbability_of_weakLimit
    m k hk hK hWidth hρ.le hRatio r hr hr' hRadius left U hU hSub hCount hWeak
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  exact tendsto_circleMassBrownianZoom_at_site_nhdsNE (Real.sqrt ρ)
    (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak) hAC
    (ringWindowScaledMassProbability_weakLimit_circleLaw_reflect m k hk hK left U hU hBulk hCount hWeak)
    (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak) t

end NHBandPoisson
