module

public import NHBandPoisson.CrossoverCenterReducedPalmDensity
public import NHBandPoisson.TranslatedPoissonConfigurationLaw

/-! The mixed count moment of the center process equals the diagonal
intensity and the reduced Palm mass from its continuous pair density. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped CompactlySupported ENNReal Topology

namespace NHBandPoisson

private theorem integral_crossoverCenterReducedPalmDensity_translate_disk
    {τ : ℝ} (hτ : 0<τ) (y : ℂ) (R : ℝ) :
    (∫ z in closedBall (0:ℂ) R,crossoverCenterReducedPalmDensity hτ (z-y)) =
      (crossoverPalmDensityMeasure (crossoverCenterReducedPalmDensity hτ)).real (closedBall (-y) R) := by
  let q := crossoverCenterReducedPalmDensity hτ
  let A := closedBall (0:ℂ) R
  let B := closedBall (-y) R
  have hB : MeasurableSet B := measurableSet_closedBall
  have hT : translatedWindow y B=A := by
    ext z
    rw [translatedWindow_eq_preimage,mem_preimage,mem_closedBall,mem_closedBall]
    simp only [dist_eq_norm,sub_neg_eq_add,sub_add_cancel,sub_zero]
  have hMap := map_volume_restrict_translatedWindow_sub y hB
  rw [hT] at hMap
  have hC : Continuous q := continuous_crossoverCenterReducedPalmDensity hτ
  have hI : Integrable q ((volume:Measure ℂ).restrict B) :=
    hC.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hq : ∀ z,0≤q z := crossoverCenterReducedPalmDensity_nonneg hτ
  change (∫ z,q (z-y) ∂(volume:Measure ℂ).restrict A)=(crossoverPalmDensityMeasure q).real B
  let T (z : ℂ) := z-y
  have hTₘ : Measurable T := measurable_id.sub_const y
  have hEq := integral_map (μ:=(volume:Measure ℂ).restrict A) hTₘ.aemeasurable hC.aestronglyMeasurable
  change (∫ z,q z ∂((volume:Measure ℂ).restrict A).map T)=_ at hEq
  rw [← hEq,hMap,crossoverPalmDensityMeasure,Measure.real,withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hI (.of_forall hq)]
  exact (ENNReal.toReal_ofReal (integral_nonneg hq)).symm

set_option maxHeartbeats 7000000 in
theorem IsCrossoverCenterPointProcess.integral_centerPalmCampbell
    {τ r R : ℝ} (hτ : 0<τ) (hR : r<R)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    (hOnePoint : ∀ x,crossoverCenterCanonicalFactorialDensity 0 hτ x=Real.pi⁻¹)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (hSupport : ∀ z,r<‖z‖→f z=0) (hOne : (∫ z,f z)=1) :
    (∫ p : PlanarVagueMeasure,p.testIntegral f*p.measure.real (closedBall (0:ℂ) R) ∂ν)=
      Real.pi⁻¹+Real.pi⁻¹*(∫ y,f y*(crossoverPalmDensityMeasure (crossoverCenterReducedPalmDensity hτ)).real
        (closedBall (-y) R)) := by
  let B := closedBall (0:ℂ) R
  let μ : Measure ℂ := volume.restrict B
  let U (p : PlanarVagueMeasure) := p.restrict B
  let K (p : ℂ × ℂ) := crossoverCenterCanonicalFactorialDensity 1 hτ ![p.1,p.2]
  let H (p : ℂ × ℂ) := f p.1*K p
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBc : IsCompact B := isCompact_closedBall _ _
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBc.measure_lt_top.ne
  have hfSupport (z : ℂ) (hz : z∉B) : f z=0 := by
    apply hSupport z
    exact hR.trans (lt_of_not_ge (by simpa only [B,mem_closedBall,dist_zero_right] using hz))
  have hInt : (∫ z,f z ∂μ)=1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hfSupport).trans hOne
  obtain ⟨M,hM⟩ := hBc.exists_bound_of_continuousOn f.continuous.continuousOn
  have hF (z : ℂ) : f z≤max M 0 := by
    by_cases hz : z∈B
    · have h := hM z hz
      change ‖f z‖≤M at h
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_left _ _))
    · rw [hfSupport z hz]
      exact le_max_right _ _
  have h1 : ∀ p : PlanarVagueMeasure,planarLinearStatistic (fun _ ↦ 1) p=p.measure.real univ :=
    fun p ↦ by simp [planarLinearStatistic,integral_const]
  have hFmul (νp : PlanarVagueMeasure) : planarLinearStatistic f (U νp)*planarLinearStatistic (fun _ ↦ 1) (U νp) =
      νp.testIntegral f*νp.measure.real B := by
    have h₂ : planarLinearStatistic (fun _ ↦ 1) (U νp)=νp.measure.real B := by
      rw [h1]
      change (νp.measure.restrict B).real univ=_
      rw [Measure.real,Measure.restrict_apply_univ,← Measure.real]
    rw [h₂]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hfSupport
  let a (p : PlanarVagueMeasure) := planarLinearStatistic f p*planarLinearStatistic (fun _ ↦ 1) p
  have ha : Measurable a := (measurable_planarLinearStatistic f.continuous.measurable hf).mul
    (measurable_planarLinearStatistic measurable_const (fun _ ↦ zero_le_one))
  have h := hν.integral_product_planarLinearStatistic hτ hB hBc.isBounded f.continuous.measurable
    (g:=fun _ ↦ 1) measurable_const hf (fun _ ↦ zero_le_one) hF (fun _ ↦ le_rfl)
  change (∫ p,a p ∂(ν:Measure PlanarVagueMeasure).map U)=_ at h
  rw [integral_map (PlanarVagueMeasure.measurable_restrict hB).aemeasurable ha.aestronglyMeasurable] at h
  change (∫ p,planarLinearStatistic f (U p)*planarLinearStatistic (fun _ ↦ 1) (U p)
    ∂(ν:Measure PlanarVagueMeasure))=_ at h
  simp only [hFmul,mul_one,hOnePoint] at h
  rw [h]
  have hDiag : (∫ x : Fin 1→ℂ,f (x 0)*Real.pi⁻¹ ∂windowTupleMeasure μ 1)=Real.pi⁻¹ := by
    let e := MeasurableEquiv.funUnique (Fin 1) ℂ
    have he : MeasurePreserving e (windowTupleMeasure μ 1) μ := measurePreserving_funUnique μ (Fin 1)
    have ht := he.integral_comp' (fun z ↦ f z)
    change (∫ x : Fin 1→ℂ,f (x 0) ∂windowTupleMeasure μ 1)=(∫ z,f z ∂μ) at ht
    rw [integral_mul_const,ht,hInt,one_mul]
  have hPair : (∫ x : Fin 2→ℂ,(f (x 0)+f (x 1))*crossoverCenterCanonicalFactorialDensity 1 hτ x
      ∂windowTupleMeasure μ 2) = ∫ p,(f p.1+f p.2)*K p ∂μ.prod μ := by
    have he : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℂ _) (windowTupleMeasure μ 2) (μ.prod μ) :=
      measurePreserving_finTwoArrow μ
    have h := he.integral_comp' (fun p : ℂ × ℂ ↦ (f p.1+f p.2)*K p)
    change (∫ x : Fin 2→ℂ,(f (x 0)+f (x 1))*K (x 0,x 1) ∂windowTupleMeasure μ 2)=_ at h
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans h
    have hx : (![x 0,x 1] : Fin 2→ℂ)=x := by funext i; fin_cases i <;> simp
    simp only [K,hx]
  have hK : Continuous K := by
    apply (continuous_crossoverCenterCanonicalFactorialDensity 1 hτ).comp
    exact continuous_pi fun i ↦ by fin_cases i <;> simp <;> fun_prop
  have hHK : (μ.prod μ)=((volume:Measure ℂ).prod volume).restrict (B×ˢB) :=
    Measure.prod_restrict B B
  have hI : Integrable H (μ.prod μ) := by
    rw [hHK]
    exact ((f.continuous.comp continuous_fst).mul hK).continuousOn.integrableOn_compact (hBc.prod hBc)
  have hIs : Integrable (fun p : ℂ × ℂ ↦ H p.swap) (μ.prod μ) := by
    rw [hHK]
    exact (((f.continuous.comp continuous_fst).mul hK).comp continuous_swap).continuousOn.integrableOn_compact
      (hBc.prod hBc)
  have hSwap (p : ℂ × ℂ) : K p.swap=K p :=
    crossoverCenterCanonicalFactorialDensity_pair_swap hτ p.1 p.2
  have hPair₂ : (∫ p,(f p.1+f p.2)*K p ∂μ.prod μ)/2=∫ p,H p ∂μ.prod μ := by
    have he (p : ℂ × ℂ) : (f p.1+f p.2)*K p=H p+H p.swap := by unfold H; rw [hSwap]; change _=f p.1*K p+f p.2*K p; ring
    simp only [he]
    rw [integral_add hI hIs,
      integral_prod_swap]
    ring
  change (∫ x : Fin 1→ℂ,f (x 0)*Real.pi⁻¹ ∂windowTupleMeasure μ 1)+
    (∫ x : Fin 2→ℂ,(f (x 0)+f (x 1))*crossoverCenterCanonicalFactorialDensity 1 hτ x
      ∂windowTupleMeasure μ 2)/2=_
  rw [hDiag,hPair,hPair₂]
  congr 1
  rw [integral_prod H hI]
  have hInner (y : ℂ) : (∫ z,H (y,z) ∂μ)=Real.pi⁻¹*(f y*
      (crossoverPalmDensityMeasure (crossoverCenterReducedPalmDensity hτ)).real (closedBall (-y) R)) := by
    have hPoint (z : ℂ) : H (y,z)= (Real.pi⁻¹*f y)*crossoverCenterReducedPalmDensity hτ (z-y) := by
      unfold H K
      rw [crossoverCenterCanonicalFactorialDensity_pair_difference]
      ring
    simp only [hPoint]
    rw [integral_const_mul,integral_crossoverCenterReducedPalmDensity_translate_disk hτ y R]
    ring
  simp_rw [hInner]
  rw [integral_const_mul]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [hfSupport y hy,zero_mul]

end NHBandPoisson
