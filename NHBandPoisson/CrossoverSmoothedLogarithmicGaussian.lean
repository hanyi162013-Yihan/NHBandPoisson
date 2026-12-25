module

public import NHBandPoisson.CrossoverLogarithmicDiskSmoothing
public import NHBandPoisson.CrossoverLogarithmicGaussianCircle

/-! Absolute-integrability estimates for the Gaussian representation
of the smoothed logarithmic disk kernel. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal

namespace NHBandPoisson

theorem measurePreserving_neg_crossoverArcUniformDiskShift (δ : ℝ) :
    MeasurePreserving (fun z : ℂ ↦ -z) (crossoverArcUniformDiskShift δ)
      (crossoverArcUniformDiskShift δ) := by
  let e := MeasurableEquiv.neg ℂ
  have hpre : e ⁻¹' closedBall (0:ℂ) δ=closedBall 0 δ := by
    ext z
    change -z∈closedBall 0 δ ↔ z∈closedBall 0 δ
    simp only [mem_closedBall,dist_zero_right,norm_neg]
  refine ⟨e.measurable,?_⟩
  change (crossoverArcUniformDiskShift δ).map e=crossoverArcUniformDiskShift δ
  have he : (volume : Measure ℂ).map e=volume := (Measure.measurePreserving_neg (volume : Measure ℂ)).map_eq
  rw [crossoverArcUniformDiskShift,Measure.map_smul _ e.measurable.aemeasurable,
    ← hpre,← e.restrict_map,he,hpre]

private theorem norm_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    ‖Real.exp (-u)-Real.exp (-v)‖≤‖u-v‖ := by
  have hOrdered (u v : ℝ) (hu : 0≤u) (huv : u≤v) :
      ‖Real.exp (-u)-Real.exp (-v)‖≤‖u-v‖ := by
    have hExp : Real.exp (-v)≤Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg huv)
    have hD := Real.add_one_le_exp (u-v)
    have hOne : Real.exp (u-v)≤1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr huv)
    have hSmall : 0≤1-Real.exp (u-v) := sub_nonneg.mpr hOne
    have hPos : Real.exp (-u)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hExp),Real.norm_of_nonpos (sub_nonpos.mpr huv)]
    calc
      _ = Real.exp (-u)*(1-Real.exp (u-v)) := by
        rw [mul_sub,mul_one,← Real.exp_add]
        congr 2
        ring
      _ ≤ 1*(1-Real.exp (u-v)) := mul_le_mul_of_nonneg_right hPos hSmall
      _ ≤ -(u-v) := by linarith
  rcases le_total u v with h|h
  · exact hOrdered u v hu h
  · simpa only [norm_sub_rev] using hOrdered v u hv h

private theorem norm_crossoverPlaneGaussian_sub_le {t : ℝ} (ht : 0≤t) (z a : ℂ) :
    ‖crossoverPlaneGaussian t z-crossoverPlaneGaussian t (z+a)‖≤t*(‖z‖+‖a‖)^2 := by
  let B := (‖z‖+‖a‖)^2
  have h₁ : ‖z‖^2≤B := pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) _
  have h₂ : ‖z+a‖^2≤B := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
  refine (norm_exp_neg_sub_exp_neg_le (mul_nonneg ht (sq_nonneg _)) (mul_nonneg ht (sq_nonneg _))).trans ?_
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [h₂,sq_nonneg ‖z‖],by linarith only [h₁,sq_nonneg ‖z+a‖]⟩

theorem norm_crossoverPlaneGaussianSymmetricDifference_div_le {t : ℝ} (ht : 0<t) (z a : ℂ) :
    ‖crossoverPlaneGaussianSymmetricDifference t a z/t‖≤(‖z‖+‖a‖)^2 := by
  have h := norm_add_le (crossoverPlaneGaussian t z-crossoverPlaneGaussian t (z+a))
    (crossoverPlaneGaussian t z-crossoverPlaneGaussian t (z+(-a)))
  have hE : crossoverPlaneGaussianSymmetricDifference t a z=
      ((crossoverPlaneGaussian t z-crossoverPlaneGaussian t (z+a))+
        (crossoverPlaneGaussian t z-crossoverPlaneGaussian t (z+(-a))))/2 := by
    simp only [crossoverPlaneGaussianSymmetricDifference,sub_eq_add_neg]
    ring
  rw [hE,norm_div,norm_div,Real.norm_of_nonneg ht.le,show ‖(2:ℝ)‖=2 by norm_num]
  apply (div_le_iff₀ ht).mpr
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have h₁ := norm_crossoverPlaneGaussian_sub_le ht.le z a
  have h₂ := norm_crossoverPlaneGaussian_sub_le ht.le z (-a)
  rw [norm_neg] at h₂
  linarith only [h,h₁,h₂]

private theorem lintegral_crossoverPlaneGaussian {t : ℝ} (ht : 0<t) :
    (∫⁻ z,ENNReal.ofReal (crossoverPlaneGaussian t z))=ENNReal.ofReal (Real.pi/t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_crossoverPlaneGaussian ht)
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact congrArg ENNReal.ofReal (integral_complex_exp_neg_mul_norm_sq ht)

theorem lintegral_crossoverPlaneGaussian_diskShift_le {t δ : ℝ} (ht : 0<t) (hδ : 0<δ) (z : ℂ) :
    (∫⁻ u,ENNReal.ofReal (crossoverPlaneGaussian t (z+u)) ∂crossoverArcUniformDiskShift δ)≤
      ENNReal.ofReal ((δ^2*t)⁻¹) := by
  rw [crossoverArcUniformDiskShift,lintegral_smul_measure,smul_eq_mul]
  refine (mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)).trans ?_
  have hM : Measurable (fun u ↦ ENNReal.ofReal (crossoverPlaneGaussian t u)) := by
    unfold crossoverPlaneGaussian
    fun_prop
  rw [(measurePreserving_add_left (volume : Measure ℂ) z).lintegral_comp hM,lintegral_crossoverPlaneGaussian ht,
    ← ENNReal.ofReal_mul (by positivity)]
  have hCancel : (Real.pi*δ^2)⁻¹*(Real.pi/t)=(δ^2*t)⁻¹ := by
    field_simp [Real.pi_pos.ne',hδ.ne',ht.ne']
  rw [hCancel]

private theorem integrable_crossoverPlaneGaussian_diskShift {t δ : ℝ} (ht : 0<t) (hδ : 0<δ) (z : ℂ) :
    Integrable (fun u ↦ crossoverPlaneGaussian t (z+u)) (crossoverArcUniformDiskShift δ) := by
  have : IsProbabilityMeasure (crossoverArcUniformDiskShift δ) :=
    isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  have hf : Measurable (fun u ↦ crossoverPlaneGaussian t (z+u)) := by unfold crossoverPlaneGaussian; fun_prop
  refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [crossoverPlaneGaussian,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht.le (sq_nonneg _))

private theorem integral_crossoverPlaneGaussian_diskShift_le {t δ : ℝ} (ht : 0<t) (hδ : 0<δ) (z : ℂ) :
    (∫ u,crossoverPlaneGaussian t (z+u) ∂crossoverArcUniformDiskShift δ)≤(δ^2*t)⁻¹ := by
  have hPos : (0:ℝ)≤(δ^2*t)⁻¹ := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hPos).mp
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_crossoverPlaneGaussian_diskShift ht hδ z)
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact lintegral_crossoverPlaneGaussian_diskShift_le ht hδ z

private theorem norm_crossoverPlaneGaussianSymmetricDifference_div_le_sum
    {t : ℝ} (ht : 0<t) (a z : ℂ) :
    ‖crossoverPlaneGaussianSymmetricDifference t a z/t‖≤
      (crossoverPlaneGaussian t z+(crossoverPlaneGaussian t (z+a)+crossoverPlaneGaussian t (z-a))/2)/t := by
  unfold crossoverPlaneGaussianSymmetricDifference
  rw [norm_div,Real.norm_of_nonneg ht.le]
  apply div_le_div_of_nonneg_right _ ht.le
  refine (norm_sub_le _ _).trans_eq ?_
  unfold crossoverPlaneGaussian
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_of_nonneg
    (div_nonneg (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (by norm_num))]

theorem integral_norm_crossoverPlaneGaussianSymmetricDifference_diskShift_le
    {t δ : ℝ} (ht : 0<t) (hδ : 0<δ) (a z : ℂ) :
    (∫ u,‖crossoverPlaneGaussianSymmetricDifference t a (z+u)/t‖ ∂crossoverArcUniformDiskShift δ)≤
      2/(δ^2*t^2) := by
  let μ := crossoverArcUniformDiskShift δ
  let f (x u : ℂ) := crossoverPlaneGaussian t (x+u)
  let g (u : ℂ) := crossoverPlaneGaussianSymmetricDifference t a (z+u)/t
  let H (u : ℂ) := (f z u+(f (z+a) u+f (z-a) u)/2)/t
  have hf (x : ℂ) : Integrable (f x) μ := integrable_crossoverPlaneGaussian_diskShift ht hδ x
  have hShuffle (u : ℂ) : (z+u+a)=(z+a)+u := by abel
  have hShuffle' (u : ℂ) : (z+u-a)=(z-a)+u := by abel
  have hFI : Integrable g μ := by
    have he (u : ℂ) : g u=(f z u-(f (z+a) u+f (z-a) u)/2)/t := by
      simp only [g,crossoverPlaneGaussianSymmetricDifference,hShuffle,hShuffle',f]
    rw [funext he]
    exact ((hf z).sub (((hf (z+a)).add (hf (z-a))).div_const _)).div_const _
  have hH : Integrable H μ := ((hf z).add (((hf (z+a)).add (hf (z-a))).div_const _)).div_const _
  have hDom (u : ℂ) : ‖g u‖≤H u := by
    simpa only [g,H,hShuffle,hShuffle',f] using norm_crossoverPlaneGaussianSymmetricDifference_div_le_sum ht a (z+u)
  change (∫ u,‖g u‖ ∂μ)≤_
  refine (integral_mono hFI.norm hH hDom).trans ?_
  have hInt : (∫ u,H u ∂μ)=((∫ u,f z u ∂μ)+((∫ u,f (z+a) u ∂μ)+(∫ u,f (z-a) u ∂μ))/2)/t := by
    unfold H
    rw [integral_div]
    congr 1
    have h₁ : (∫ u,f z u+(f (z+a) u+f (z-a) u)/2 ∂μ)=
        (∫ u,f z u ∂μ)+(∫ u,(f (z+a) u+f (z-a) u)/2 ∂μ) :=
      integral_add (hf z) (((hf (z+a)).add (hf (z-a))).div_const _)
    rw [h₁,integral_div]
    exact congrArg (fun v ↦ (∫ u,f z u ∂μ)+v/2) (integral_add (hf (z+a)) (hf (z-a)))
  rw [hInt]
  have hBound (x : ℂ) : (∫ u,f x u ∂μ)≤(δ^2*t)⁻¹ := integral_crossoverPlaneGaussian_diskShift_le ht hδ x
  refine (div_le_div_of_nonneg_right (add_le_add (hBound z) (div_le_div_of_nonneg_right
    (add_le_add (hBound (z+a)) (hBound (z-a))) (by norm_num))) ht.le).trans_eq ?_
  field_simp [hδ.ne',ht.ne']
  ring

private theorem norm_crossoverPlaneGaussianSymmetricDifference_div_le_two_div
    {t : ℝ} (ht : 0<t) (a z : ℂ) : ‖crossoverPlaneGaussianSymmetricDifference t a z/t‖≤2/t := by
  have hG (z : ℂ) : crossoverPlaneGaussian t z≤1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (sq_nonneg _)))
  refine (norm_crossoverPlaneGaussianSymmetricDifference_div_le_sum ht a z).trans ?_
  apply div_le_div_of_nonneg_right _ ht.le
  linarith only [hG z,hG (z+a),hG (z-a)]

/-- Smearing by one planar disk removes the large-time singularity in
Frullani's formula, uniformly over bounded shifts of the base point. -/
theorem integrable_crossoverPlaneGaussianSymmetricDifference_diskShift_prod
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {δ A : ℝ} (hδ : 0<δ) (a z : Ω→ℂ) (ha : Measurable a) (hz : Measurable z)
    (hBound : ∀ᵐ i ∂ν,‖z i‖+‖a i‖≤A) :
    Integrable (fun p : ℝ × (Ω × ℂ) ↦
      crossoverPlaneGaussianSymmetricDifference p.1 (a p.2.1) (z p.2.1+p.2.2)/p.1)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (ν.prod (crossoverArcUniformDiskShift δ))) := by
  let μ := crossoverArcUniformDiskShift δ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  let G (p : ℝ × (Ω × ℂ)) := crossoverPlaneGaussianSymmetricDifference p.1 (a p.2.1) (z p.2.1+p.2.2)/p.1
  have hG : Measurable G := by unfold G crossoverPlaneGaussianSymmetricDifference crossoverPlaneGaussian; fun_prop
  let N (t : ℝ) := ∫ p : Ω × ℂ,‖G (t,p)‖ ∂ν.prod μ
  have hN (t : ℝ) : 0≤N t := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hPart (t : ℝ) (ht : 0<t) : Integrable (fun p : Ω × ℂ ↦ G (t,p)) (ν.prod μ) :=
    (integrable_const (2/t)).mono'
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun p ↦
        norm_crossoverPlaneGaussianSymmetricDifference_div_le_two_div ht (a p.1) (z p.1+p.2))
  have hIter (t : ℝ) (ht : 0<t) : N t=(∫ i,∫ u,‖G (t,(i,u))‖ ∂μ ∂ν) :=
    integral_prod _ (hPart t ht).norm
  have hSmall (t : ℝ) (ht : 0<t) : N t≤ν.real univ*(A+δ)^2 := by
    rw [hIter t ht]
    have hI : Integrable (fun i ↦ ∫ u,‖G (t,(i,u))‖ ∂μ) ν := (hPart t ht).norm.integral_prod_left
    calc
      _ ≤ ∫ _ : Ω,(A+δ)^2 ∂ν := by
        apply integral_mono_ae hI (integrable_const _)
        filter_upwards [hBound] with i hi
        have hiF : Integrable (fun u ↦ ‖G (t,(i,u))‖) μ :=
          (integrable_const (2/t)).mono'
            ((hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).norm).aestronglyMeasurable
            (ae_of_all _ fun u ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact norm_crossoverPlaneGaussianSymmetricDifference_div_le_two_div ht (a i) (z i+u))
        have hiB : (∫ u,‖G (t,(i,u))‖ ∂μ)≤∫ _ : ℂ,(A+δ)^2 ∂μ := by
          apply integral_mono_ae hiF (integrable_const _)
          filter_upwards [ae_norm_le_crossoverArcUniformDiskShift δ] with u hu
          refine (norm_crossoverPlaneGaussianSymmetricDifference_div_le ht (z i+u) (a i)).trans ?_
          apply pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
          linarith only [norm_add_le (z i) u,hi,hu]
        simpa using hiB
      _ = _ := by rw [integral_const,smul_eq_mul]
  have hLarge (t : ℝ) (ht : 0<t) : N t≤ν.real univ*(2/(δ^2*t^2)) := by
    rw [hIter t ht]
    calc
      _ ≤ ∫ _ : Ω,2/(δ^2*t^2) ∂ν := integral_mono (hPart t ht).norm.integral_prod_left
        (integrable_const _) (fun i ↦ integral_norm_crossoverPlaneGaussianSymmetricDifference_diskShift_le ht hδ (a i) (z i))
      _ = _ := by rw [integral_const,smul_eq_mul]
  let F (t : ℝ) := if t≤1 then ν.real univ*(A+δ)^2 else (ν.real univ*(2/δ^2))*(t^2)⁻¹
  have hF : IntegrableOn F (Ioi (0:ℝ)) := by
    have hU : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0 := by
      ext t
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (h|h)
        · exact h.1
        · exact zero_lt_one.trans h
      · intro ht
        exact (le_or_gt t 1).elim (fun h ↦ Or.inl ⟨ht,h⟩) Or.inr
    rw [← hU,integrableOn_union]
    constructor
    · exact (integrableOn_const (C:=ν.real univ*(A+δ)^2) (μ:=volume)
        (s:=Ioc (0:ℝ) 1) (by simp)).congr_fun (fun t ht ↦ by simp [F,ht.2]) measurableSet_Ioc
    · have hPow : IntegrableOn (fun t : ℝ ↦ t^(-2:ℝ)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      exact IntegrableOn.congr_fun (hPow.const_mul (ν.real univ*(2/δ^2))) (fun t ht ↦ by
        have ht' : 0<t := zero_lt_one.trans ht
        rw [Real.rpow_neg ht'.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
        simp [F,not_le_of_gt ht]) measurableSet_Ioi
  refine (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hPart t ht
  · refine hF.mono' hG.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖N t‖≤F t
    rw [Real.norm_of_nonneg (hN t)]
    by_cases ht₁ : t≤1
    · simpa only [F,ite_eq_left ht₁] using hSmall t ht
    · dsimp only [F]
      rw [ite_eq_right ht₁]
      refine (hLarge t ht).trans_eq ?_
      field_simp [hδ.ne',ht.ne']

private theorem ae_diskShift_norm_ne_radius (z : ℂ) (r δ : ℝ) :
    ∀ᵐ u ∂crossoverArcUniformDiskShift δ,‖z+u‖≠r := by
  have h : ∀ᵐ w ∂(crossoverArcUniformDiskShift δ).map (fun u ↦ z+u),‖w‖≠r := by
    rw [map_crossoverArcUniformDiskShift_add,ae_iff]
    have hSet : {a : ℂ | ¬‖a‖≠r}=sphere 0 r := by
      ext a
      simp only [mem_ofPred_eq,not_ne_iff,mem_sphere,dist_zero_right]
    rw [hSet,Measure.smul_apply,Measure.restrict_apply isClosed_sphere.measurableSet]
    exact smul_eq_zero_of_right _
      (measure_mono_null inter_subset_left ((volume : Measure ℂ).addHaar_sphere 0 r))
  exact ((ae_map_iff (continuous_const.add continuous_id).measurable.aemeasurable
    ((measurableSet_eq_fun measurable_norm measurable_const).compl)).mp h)

private theorem lintegral_crossoverLogarithmicDiskDensity_diskShift_ne_top
    {r δ : ℝ} (hr : 0<r) (z : ℂ) :
    (∫⁻ u,crossoverLogarithmicDiskDensity r (z+u) ∂crossoverArcUniformDiskShift δ)≠⊤ := by
  rw [crossoverArcUniformDiskShift,lintegral_smul_measure,smul_eq_mul]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  have h : (∫⁻ u in closedBall (0:ℂ) δ,crossoverLogarithmicDiskDensity r (z+u))≤1 := by
    have hi := lintegral_mono' (μ:=(volume : Measure ℂ).restrict (closedBall 0 δ))
      (ν:=(volume : Measure ℂ)) Measure.restrict_le_self
      (f:=fun u ↦ crossoverLogarithmicDiskDensity r (z+u)) le_rfl
    apply hi.trans_eq
    rw [(measurePreserving_add_left (volume : Measure ℂ) z).lintegral_comp
      (measurable_crossoverLogarithmicDiskDensity r),lintegral_crossoverLogarithmicDiskDensity hr]
  exact (h.trans_lt ENNReal.one_lt_top).ne

theorem crossoverSmoothedLogarithmicDiskDensity_toReal_eq_integrated_gaussian
    {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (z : ℂ) :
    (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal=(Real.pi*r^2)⁻¹*
      ∫ u,(∫ v,(∫ a,(∫ t in Ioi (0:ℝ),crossoverPlaneGaussianSymmetricDifference t a (z+u-v)/t)
        ∂crossoverCircleProbability r) ∂crossoverArcUniformDiskShift δ) ∂crossoverArcUniformDiskShift δ := by
  let μ := crossoverArcUniformDiskShift δ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  let K := crossoverLogarithmicDiskDensity r
  let F (u v : ℂ) := K (z+u+v)
  have hF : Measurable (Function.uncurry F) := (measurable_crossoverLogarithmicDiskDensity r).comp
    ((measurable_const.add measurable_fst).add measurable_snd)
  have hInner (u : ℂ) : (∫ v,(F u v).toReal ∂μ)=(∫⁻ v,F u v ∂μ).toReal :=
    integral_toReal ((hF.comp (measurable_const.prodMk measurable_id)).aemeasurable)
      (ae_of_all _ (fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have hE : (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal=
      ∫ u,(∫ v,(F u v).toReal ∂μ) ∂μ := by
    simp_rw [hInner]
    exact (integral_toReal hF.lintegral_prod_right'.aemeasurable
      (ae_of_all _ fun u ↦ (lintegral_crossoverLogarithmicDiskDensity_diskShift_ne_top hr (z+u)).lt_top)).symm
  rw [hE,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [← integral_const_mul]
  have hNeg : (∫ v,(K (z+u-v)).toReal ∂μ)=(∫ v,(F u v).toReal ∂μ) := by
    exact (measurePreserving_neg_crossoverArcUniformDiskShift δ).integral_comp
      (MeasurableEquiv.neg ℂ).measurableEmbedding (fun v ↦ (K (z+u+v)).toReal)
  rw [← hNeg]
  apply integral_congr_ae
  have hAvoid := (measurePreserving_neg_crossoverArcUniformDiskShift δ).quasiMeasurePreserving.ae
    ((ae_diskShift_norm_ne_radius (z+u) 0 δ).and (ae_diskShift_norm_ne_radius (z+u) r δ))
  filter_upwards [hAvoid] with v hv
  have hv₀ : z+u-v≠0 := norm_ne_zero_iff.mp hv.1
  rw [integral_crossoverCircleProbability_integral_crossoverPlaneGaussianSymmetricDifference_div
    hr (z+u-v) hv₀ hv.2]
  have hC : 0≤2/(Real.pi*r^2) := by positivity
  simp only [K,crossoverLogarithmicDiskDensity,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (logarithmicDiskWeight_nonneg _ _)]
  ring

end NHBandPoisson
