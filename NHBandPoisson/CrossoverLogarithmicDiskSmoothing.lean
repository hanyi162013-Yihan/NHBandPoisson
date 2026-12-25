module

public import NHBandPoisson.CrossoverLogarithmicDiskIntegral
public import NHBandPoisson.CrossoverArcConditionalShift
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Smearing the normalized logarithmic disk kernel by two uniform disks
preserves its mass, bounds its diagonal, and admits the enlarged
logarithmic envelope away from the diagonal. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal

namespace NHBandPoisson

def crossoverLogarithmicDiskDensity (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2/(Real.pi*r^2))*ENNReal.ofReal (logarithmicDiskWeight r z)

theorem measurable_crossoverLogarithmicDiskDensity (r : ℝ) :
    Measurable (crossoverLogarithmicDiskDensity r) :=
  measurable_const.mul (measurable_logarithmicDiskWeight r).ennreal_ofReal

theorem crossoverLogarithmicDiskDensity_eq_zero_of_lt_norm (r : ℝ) (z : ℂ) (h : r<‖z‖) :
    crossoverLogarithmicDiskDensity r z=0 := by
  simp [crossoverLogarithmicDiskDensity,logarithmicDiskWeight,h.not_ge]

theorem lintegral_crossoverLogarithmicDiskDensity {r : ℝ} (hr : 0<r) :
    (∫⁻ z,crossoverLogarithmicDiskDensity r z)=1 := by
  simp only [crossoverLogarithmicDiskDensity]
  rw [lintegral_const_mul _
    (measurable_logarithmicDiskWeight r).ennreal_ofReal,← ofReal_integral_eq_lintegral_ofReal
    (integrable_logarithmicDiskWeight hr) (ae_of_all _ (logarithmicDiskWeight_nonneg r)),
    integral_logarithmicDiskWeight hr,← ENNReal.ofReal_mul (by positivity)]
  convert ENNReal.ofReal_one using 1
  field_simp

def crossoverSmoothedLogarithmicDiskDensity (r δ : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ u,∫⁻ v,crossoverLogarithmicDiskDensity r (z+u+v) ∂crossoverArcUniformDiskShift δ
    ∂crossoverArcUniformDiskShift δ

private theorem measurable_crossoverLogarithmicDiskDensity_add_three (r : ℝ) :
    Measurable (fun p : (ℂ × ℂ) × ℂ ↦ crossoverLogarithmicDiskDensity r (p.1.1+p.1.2+p.2)) :=
  (measurable_crossoverLogarithmicDiskDensity r).comp ((measurable_fst.fst.add measurable_fst.snd).add measurable_snd)

theorem measurable_crossoverSmoothedLogarithmicDiskDensity (r δ : ℝ) (hδ : 0<δ) :
    Measurable (crossoverSmoothedLogarithmicDiskDensity r δ) := by
  have := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  exact (measurable_crossoverLogarithmicDiskDensity_add_three r).lintegral_prod_right'.lintegral_prod_right'

private theorem lintegral_crossoverLogarithmicDiskDensity_add_left
    {r : ℝ} (hr : 0<r) (b : ℂ) :
    (∫⁻ z,crossoverLogarithmicDiskDensity r (b+z))=1 := by
  rw [(measurePreserving_add_left (volume : Measure ℂ) b).lintegral_comp
    (measurable_crossoverLogarithmicDiskDensity r),lintegral_crossoverLogarithmicDiskDensity hr]

theorem crossoverSmoothedLogarithmicDiskDensity_le
    {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (z : ℂ) :
    crossoverSmoothedLogarithmicDiskDensity r δ z≤ENNReal.ofReal ((Real.pi*δ^2)⁻¹) := by
  let μ := crossoverArcUniformDiskShift δ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  let c := ENNReal.ofReal ((Real.pi*δ^2)⁻¹)
  calc
    crossoverSmoothedLogarithmicDiskDensity r δ z ≤ ∫⁻ _u : ℂ,c ∂μ := by
      apply lintegral_mono
      intro u
      change (∫⁻ v,crossoverLogarithmicDiskDensity r (z+u+v) ∂μ)≤c
      rw [show μ=c • (volume : Measure ℂ).restrict (closedBall 0 δ) by rfl,
        lintegral_smul_measure,smul_eq_mul]
      have hInner : (∫⁻ v in closedBall (0:ℂ) δ,crossoverLogarithmicDiskDensity r (z+u+v))≤1 := by
        rw [← lintegral_crossoverLogarithmicDiskDensity_add_left hr (z+u)]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      exact (mul_le_mul' le_rfl hInner).trans_eq (mul_one c)
    _ = c := by simp

theorem crossoverSmoothedLogarithmicDiskDensity_eq_zero_of_lt_norm
    (r δ : ℝ) (z : ℂ) (hz : r+2*δ<‖z‖) :
    crossoverSmoothedLogarithmicDiskDensity r δ z=0 := by
  unfold crossoverSmoothedLogarithmicDiskDensity
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_norm_le_crossoverArcUniformDiskShift δ] with u hu
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_norm_le_crossoverArcUniformDiskShift δ] with v hv
  apply crossoverLogarithmicDiskDensity_eq_zero_of_lt_norm
  have h : ‖z‖≤‖z+u+v‖+‖u‖+‖v‖ := by
    have h₁ := norm_sub_le (z+u+v) (u+v)
    have h₂ := norm_add_le u v
    rw [add_assoc,add_sub_cancel_right,← add_assoc z u v] at h₁
    linarith
  linarith

theorem lintegral_crossoverSmoothedLogarithmicDiskDensity
    {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) :
    (∫⁻ z,crossoverSmoothedLogarithmicDiskDensity r δ z)=1 := by
  let μ := crossoverArcUniformDiskShift δ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  let G (p : (ℂ × ℂ) × ℂ) := crossoverLogarithmicDiskDensity r (p.1.1+p.1.2+p.2)
  have hG : Measurable G := measurable_crossoverLogarithmicDiskDensity_add_three r
  change (∫⁻ z,∫⁻ u,∫⁻ v,G ((z,u),v) ∂μ ∂μ)=1
  rw [← lintegral_prod _ hG.lintegral_prod_right'.aemeasurable,
    lintegral_prod_symm _ hG.lintegral_prod_right'.aemeasurable]
  have hInner (u : ℂ) : (∫⁻ z,∫⁻ v,G ((z,u),v) ∂μ)=1 := by
    have hU : Measurable (fun p : ℂ × ℂ ↦ G ((p.1,u),p.2)) :=
      hG.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    rw [← lintegral_prod _ hU.aemeasurable,lintegral_prod_symm _ hU.aemeasurable]
    have hT (v : ℂ) : (∫⁻ z,G ((z,u),v))=1 := by
      change (∫⁻ z,crossoverLogarithmicDiskDensity r (z+u+v))=1
      simp only [add_assoc,add_comm _ (u+v)]
      simpa only [add_assoc] using lintegral_crossoverLogarithmicDiskDensity_add_left hr (u+v)
    simp [hT]
  simp [hInner]

/-- The two shifts move the argument by at most twice the smoothing
radius. In the outer collar this gives the larger-radius log envelope. -/
theorem crossoverSmoothedLogarithmicDiskDensity_le_outer
    {r δ : ℝ} (hδ : 0<δ) (hsmall : 8*δ≤r) (z : ℂ) (hz : r-2*δ≤‖z‖) :
    crossoverSmoothedLogarithmicDiskDensity r δ z≤
      ENNReal.ofReal (((r+4*δ)/r)^2)*crossoverLogarithmicDiskDensity (r+4*δ) z := by
  let s := r+4*δ
  let C := ENNReal.ofReal ((s/r)^2)*crossoverLogarithmicDiskDensity s z
  have hr : 0<r := by linarith
  have hs : 0<s := by unfold s; positivity
  have hδr := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  have hD : 0<‖z‖-2*δ := by linarith
  calc
    crossoverSmoothedLogarithmicDiskDensity r δ z ≤
        ∫⁻ _ : ℂ,∫⁻ _ : ℂ,C ∂crossoverArcUniformDiskShift δ ∂crossoverArcUniformDiskShift δ := by
      apply lintegral_mono_ae
      filter_upwards [ae_norm_le_crossoverArcUniformDiskShift δ] with u hu
      apply lintegral_mono_ae
      filter_upwards [ae_norm_le_crossoverArcUniformDiskShift δ] with v hv
      let w := z+u+v
      have hW : ‖z‖-2*δ≤‖w‖ := by
        have h₁ := norm_sub_le w (u+v)
        have h₂ := norm_add_le u v
        rw [show w-(u+v)=z by dsimp only [w]; abel] at h₁
        linarith
      by_cases hw : r<‖w‖
      · rw [crossoverLogarithmicDiskDensity_eq_zero_of_lt_norm _ _ hw]
        exact zero_le
      have hw₀ := hD.trans_le hW
      have hz₀ : 0<‖z‖ := by linarith
      have hzs : ‖z‖≤s := by
        unfold s
        have hw' : ‖w‖≤r := le_of_not_gt hw
        linarith
      have hRatio : r*‖w‖⁻¹≤s*‖z‖⁻¹ := by
        rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hw₀ hz₀]
        have hSmall : 0≤2*δ*(r-8*δ) := by positivity [sub_nonneg.mpr hsmall]
        have hAway : 0≤4*δ*(‖z‖-(r-2*δ)) := by positivity [sub_nonneg.mpr hz]
        have hMultiply := mul_le_mul_of_nonneg_left hW hs.le
        dsimp only [s] at hMultiply ⊢
        linarith only [hSmall,hAway,hMultiply]
      have hLog := Real.log_le_log (mul_pos hr (inv_pos.mpr hw₀)) hRatio
      change crossoverLogarithmicDiskDensity r w≤C
      simp only [C,crossoverLogarithmicDiskDensity,logarithmicDiskWeight,ite_eq_left (le_of_not_gt hw),ite_eq_left hzs]
      rw [← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _)]
      have hCancel : (s/r)^2*(2/(Real.pi*s^2))=2/(Real.pi*r^2) := by
        field_simp [Real.pi_pos.ne',hr.ne',hs.ne']
      rw [hCancel]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hLog)
    _ = C := by simp

private theorem eventuallyEq_logarithmicDiskWeight_on_circle {r t : ℝ} {z : ℂ}
    (hr : 0<r) (ht : 0<t) (hcap : ‖z‖+t≤r) :
    (fun u : ℂ ↦ logarithmicDiskWeight r (z+u)) =ᶠ[codiscreteWithin (sphere 0 |t|)]
      fun u ↦ Real.log r-Real.log ‖z+u‖ := by
  filter_upwards [self_mem_codiscreteWithin (sphere (0:ℂ) |t|),
    compl_singleton_mem_codiscreteWithin (s:=sphere (0:ℂ) |t|) (-z)] with u hu hu₀
  have hn : ‖u‖=t := by simpa only [mem_sphere,dist_zero_right,abs_of_pos ht] using hu
  have hBound : ‖z+u‖≤r := (norm_add_le _ _).trans (hn ▸ hcap)
  have hn₀ : ‖z+u‖≠0 := norm_ne_zero_iff.mpr (by
    intro h
    exact hu₀ (by simpa only [mem_singleton_iff] using eq_neg_of_add_eq_zero_right h))
  rw [logarithmicDiskWeight,ite_eq_left hBound,← div_eq_mul_inv,Real.log_div hr.ne' hn₀]

private theorem circleIntegrable_logarithmicDiskWeight_add {r t : ℝ} {z : ℂ}
    (hr : 0<r) (ht : 0<t) (hcap : ‖z‖+t≤r) :
    CircleIntegrable (fun u ↦ logarithmicDiskWeight r (z+u)) 0 t := by
  have he := eventuallyEq_logarithmicDiskWeight_on_circle hr ht hcap
  have hE : (fun u ↦ logarithmicDiskWeight r (z+circleMap 0 t u)) =ᵐ[volume.restrict (uIoc 0 (2*Real.pi))]
      fun u ↦ Real.log r-Real.log ‖z+circleMap 0 t u‖ := by
    apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
    apply codiscreteWithin_mono (by tauto) (circleMap_preimage_codiscrete ht.ne' he)
  have hG : CircleIntegrable (fun u : ℂ ↦ Real.log ‖z+u‖) 0 t :=
    MeromorphicOn.circleIntegrable_log_norm (f:=fun u : ℂ ↦ z+u) (fun _ _ ↦ by fun_prop)
  exact ((circleIntegrable_const (Real.log r) 0 t).sub hG).congr_ae hE.symm

theorem circleAverage_logarithmicDiskWeight_add_le {r t : ℝ} {z : ℂ}
    (hr : 0<r) (ht : 0<t) (hz : z≠0) (hcap : ‖z‖+t≤r) :
    circleAverage (fun u ↦ logarithmicDiskWeight r (z+u)) 0 t≤logarithmicDiskWeight r z := by
  rw [circleAverage_congr_codiscreteWithin (eventuallyEq_logarithmicDiskWeight_on_circle hr ht hcap) ht.ne']
  have hG : CircleIntegrable (fun u : ℂ ↦ Real.log ‖z+u‖) 0 t :=
    MeromorphicOn.circleIntegrable_log_norm (f:=fun u : ℂ ↦ z+u) (fun _ _ ↦ by fun_prop)
  rw [circleAverage_fun_sub (circleIntegrable_const (Real.log r) 0 t) hG,circleAverage_const]
  have hAvg : circleAverage (fun u : ℂ ↦ Real.log ‖z+u‖) 0 t =
      Real.log t+Real.posLog (t⁻¹*‖z‖) := by
    simpa only [sub_neg_eq_add,zero_add,add_comm z] using
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a:=-z) (c:=0) ht.ne'
  have hn := norm_ne_zero_iff.mpr hz
  have hLower : Real.log ‖z‖≤Real.log t+Real.posLog (t⁻¹*‖z‖) := by
    have h : Real.log (t⁻¹*‖z‖)≤Real.posLog (t⁻¹*‖z‖) := le_max_right _ _
    conv at h => lhs; rw [Real.log_mul (inv_ne_zero ht.ne') hn,Real.log_inv]
    linarith
  rw [hAvg,logarithmicDiskWeight,ite_eq_left (by linarith : ‖z‖≤r),← div_eq_mul_inv,
    Real.log_div hr.ne' hn]
  linarith

private theorem complex_polarCoord_symm_eq_circleMap (t θ : ℝ) :
    Complex.polarCoord.symm (t,θ)=circleMap 0 t θ := by
  rw [Complex.polarCoord_symm_apply,circleMap,zero_add,Complex.exp_mul_I]
  simp

private theorem lintegral_closedBall_eq_polar (δ : ℝ) (f : ℂ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in closedBall (0:ℂ) δ,f u)=
      ∫⁻ t in Ioc 0 δ,∫⁻ θ in Ioo (-Real.pi) Real.pi,ENNReal.ofReal t*f (circleMap 0 t θ) := by
  let S := closedBall (0:ℂ) δ
  let B := Ioo (-Real.pi) Real.pi
  let G (v : ℝ × ℝ) := ENNReal.ofReal v.1*f (Complex.polarCoord.symm v)
  have hC : Continuous (fun v : ℝ × ℝ ↦ circleMap 0 v.1 v.2) := by unfold circleMap; fun_prop
  have hG : Measurable G := by
    have hEq (v : ℝ × ℝ) : Complex.polarCoord.symm v=circleMap 0 v.1 v.2 :=
      complex_polarCoord_symm_eq_circleMap v.1 v.2
    have hm : Measurable (fun v : ℝ × ℝ ↦ f (circleMap 0 v.1 v.2)) := hf.comp hC.measurable
    simp only [G,hEq]
    exact measurable_fst.ennreal_ofReal.mul hm
  rw [← lintegral_indicator measurableSet_closedBall,← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  have hEq : (∫⁻ v in (Ioi (0:ℝ)) ×ˢ B,
      ENNReal.ofReal v.1 • S.indicator f (Complex.polarCoord.symm v))=
      ∫⁻ v in Ioc 0 δ ×ˢ B,G v := by
    rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    apply lintegral_congr
    intro v
    simp only [Set.indicator,mem_prod,mem_Ioi,mem_Ioc,G,S,mem_closedBall,dist_zero_right,
      Complex.norm_polarCoord_symm,smul_eq_mul]
    by_cases hp : 0<v.1
    · by_cases hB : v.2∈Ioo (-Real.pi) Real.pi <;> by_cases hv : v.1≤δ <;>
        simp only [hp,hB,hv,abs_of_pos hp,and_true,and_false,ite_true,ite_false,mul_zero,ite_self]
    · simp only [hp,false_and,ite_false]
  rw [hEq,Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod _ hG.aemeasurable]
  simp only [G,B,complex_polarCoord_symm_eq_circleMap]

private theorem lintegral_circle_logarithmicDiskWeight_le {r t : ℝ} {z : ℂ}
    (hr : 0<r) (ht : 0<t) (hz : z≠0) (hcap : ‖z‖+t≤r) :
    (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (logarithmicDiskWeight r (z+circleMap 0 t θ)))≤
      ENNReal.ofReal (2*Real.pi)*ENNReal.ofReal (logarithmicDiskWeight r z) := by
  let f (u : ℂ) := logarithmicDiskWeight r (z+u)
  let g (θ : ℝ) := f (circleMap 0 t θ)
  have hG : Function.Periodic g (2*Real.pi) := (periodic_circleMap 0 t).comp f
  have hInt : IntervalIntegrable g volume 0 (2*Real.pi) :=
    circleIntegrable_logarithmicDiskWeight_add hr ht hcap
  have hInt' : IntervalIntegrable g volume (-Real.pi) Real.pi := by
    have hh := (hG.intervalIntegrable_iff (t₁:=-Real.pi) (t₂:=0)).mpr (by simpa using hInt)
    rw [show -Real.pi+2*Real.pi=Real.pi by ring] at hh
    exact hh
  have hEq : (∫ θ in Ioo (-Real.pi) Real.pi,g θ)=2*Real.pi*circleAverage f 0 t := by
    have hShift := hG.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] at hShift
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      hShift,circleAverage_def,smul_eq_mul]
    change (∫ θ in 0..2*Real.pi,g θ)=2*Real.pi*((2*Real.pi)⁻¹*(∫ θ in 0..2*Real.pi,g θ))
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have hRe : (∫ θ in Ioo (-Real.pi) Real.pi,g θ)≤2*Real.pi*logarithmicDiskWeight r z := by
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (circleAverage_logarithmicDiskWeight_add_le hr ht hz hcap) (by positivity)
  change (∫⁻ θ in Ioo (-Real.pi) Real.pi,ENNReal.ofReal (g θ))≤_
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt'.1.mono_set Ioo_subset_Ioc_self)
    (ae_of_all _ fun _ ↦ logarithmicDiskWeight_nonneg _ _),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hRe

theorem lintegral_uniformDiskShift_logarithmicDiskWeight_le {r δ : ℝ} {z : ℂ}
    (hr : 0<r) (hδ : 0<δ) (hz : z≠0) (hcap : ‖z‖+δ≤r) :
    (∫⁻ u,ENNReal.ofReal (logarithmicDiskWeight r (z+u)) ∂crossoverArcUniformDiskShift δ)≤
      ENNReal.ofReal (logarithmicDiskWeight r z) := by
  let q := ENNReal.ofReal (logarithmicDiskWeight r z)
  let f (u : ℂ) := ENNReal.ofReal (logarithmicDiskWeight r (z+u))
  let μ := crossoverArcUniformDiskShift δ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  have hf : Measurable f := ((measurable_logarithmicDiskWeight r).comp (measurable_const.add measurable_id)).ennreal_ofReal
  have h : (∫⁻ u in closedBall (0:ℂ) δ,f u)≤∫⁻ _u in closedBall (0:ℂ) δ,q := by
    rw [lintegral_closedBall_eq_polar δ f hf,lintegral_closedBall_eq_polar δ _ measurable_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hF : Measurable (fun θ ↦ f (circleMap 0 t θ)) := hf.comp (continuous_circleMap 0 t).measurable
    rw [lintegral_const_mul _ hF,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,
      show Real.pi- -Real.pi=2*Real.pi by ring]
    rw [mul_assoc,mul_comm q]
    exact mul_le_mul' le_rfl (lintegral_circle_logarithmicDiskWeight_le hr ht.1 hz (by linarith [ht.2]))
  change (∫⁻ u,f u ∂μ)≤q
  calc
    _ ≤ ∫⁻ _u : ℂ,q ∂μ := by
      dsimp only [μ,crossoverArcUniformDiskShift]
      simp only [lintegral_smul_measure,smul_eq_mul]
      exact mul_le_mul' le_rfl h
    _ = q := by simp

private theorem ae_add_ne_zero_crossoverArcUniformDiskShift (δ : ℝ) (z : ℂ) :
    ∀ᵐ u ∂crossoverArcUniformDiskShift δ,z+u≠0 := by
  rw [ae_iff]
  have h : {u : ℂ | ¬z+u≠0}={-z} := by
    ext u
    simp only [mem_ofPred_eq,not_ne_iff,mem_singleton_iff]
    exact ⟨eq_neg_of_add_eq_zero_right,fun hu ↦ by rw [hu,add_neg_cancel]⟩
  change crossoverArcUniformDiskShift δ {u : ℂ | ¬z+u≠0}=0
  rw [h,crossoverArcUniformDiskShift,Measure.smul_apply,measure_singleton,smul_zero]

theorem crossoverSmoothedLogarithmicDiskDensity_le_inner {r δ : ℝ} {z : ℂ}
    (hδ : 0<δ) (hz : z≠0) (hcap : ‖z‖+2*δ≤r) :
    crossoverSmoothedLogarithmicDiskDensity r δ z≤crossoverLogarithmicDiskDensity r z := by
  have hr : 0<r := by linarith [norm_nonneg z]
  have hOnce (y : ℂ) (hy : y≠0) (hyCap : ‖y‖+δ≤r) :
      (∫⁻ u,crossoverLogarithmicDiskDensity r (y+u) ∂crossoverArcUniformDiskShift δ)≤
        crossoverLogarithmicDiskDensity r y := by
    simp only [crossoverLogarithmicDiskDensity]
    have hF : Measurable (fun u ↦ ENNReal.ofReal (logarithmicDiskWeight r (y+u))) :=
      ((measurable_logarithmicDiskWeight r).comp (measurable_const.add measurable_id)).ennreal_ofReal
    rw [lintegral_const_mul _ hF]
    exact mul_le_mul' le_rfl (lintegral_uniformDiskShift_logarithmicDiskWeight_le hr hδ hy hyCap)
  refine le_trans (lintegral_mono_ae ?_) (hOnce z hz (by linarith))
  filter_upwards [ae_norm_le_crossoverArcUniformDiskShift δ,ae_add_ne_zero_crossoverArcUniformDiskShift δ z]
    with u hu hu₀
  exact hOnce (z+u) hu₀ (by linarith [norm_add_le z u])

theorem crossoverSmoothedLogarithmicDiskDensity_le_enlarged {r δ : ℝ} {z : ℂ}
    (hδ : 0<δ) (hsmall : 8*δ≤r) (hz : z≠0) :
    crossoverSmoothedLogarithmicDiskDensity r δ z≤
      ENNReal.ofReal (((r+4*δ)/r)^2)*crossoverLogarithmicDiskDensity (r+4*δ) z := by
  by_cases h : r-2*δ≤‖z‖
  · exact crossoverSmoothedLogarithmicDiskDensity_le_outer hδ hsmall z h
  refine (crossoverSmoothedLogarithmicDiskDensity_le_inner hδ hz (by linarith)).trans ?_
  let s := r+4*δ
  have hr : 0<r := by linarith
  have hs : 0<s := by unfold s; positivity
  have hzR : ‖z‖≤r := by linarith
  have hzS : ‖z‖≤s := by dsimp only [s]; linarith
  have hzPos : 0<‖z‖ := norm_pos_iff.mpr hz
  have hLog : Real.log (r*‖z‖⁻¹)≤Real.log (s*‖z‖⁻¹) :=
    Real.log_le_log (mul_pos hr (inv_pos.mpr hzPos)) (by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hzPos.le)
      dsimp only [s]
      linarith)
  change crossoverLogarithmicDiskDensity r z≤ENNReal.ofReal ((s/r)^2)*crossoverLogarithmicDiskDensity s z
  simp only [crossoverLogarithmicDiskDensity,logarithmicDiskWeight,ite_eq_left hzR,ite_eq_left hzS]
  rw [← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _)]
  have hCancel : (s/r)^2*(2/(Real.pi*s^2))=2/(Real.pi*r^2) := by
    field_simp [Real.pi_pos.ne',hr.ne',hs.ne']
  rw [hCancel]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hLog)

end NHBandPoisson
