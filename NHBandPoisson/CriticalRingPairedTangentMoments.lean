module

public import NHBandPoisson.CriticalRingCircleBrownianTwoSided
public import NHBandPoisson.CriticalRingLocalIncrementKurtosis

/-! The paired forward and backward limits have independent Gaussian
endpoint noises. Mixed absolute moments factor after conditioning on
the shared local mass. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

theorem map_criticalRingLocalBrownianLaw_eval_one :
    (criticalRingLocalBrownianLaw : Measure Segment).map (fun f ↦ f 1) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (3/2)*z) := by
  let μ := (criticalRingLocalBrownianLaw : Measure Segment)
  let E : Segment →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (1:unitInterval)
  let _ : IsGaussian μ := isGaussian_criticalRingLocalBrownianLaw
  have hE : HasGaussianLaw (fun f ↦ E f) μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun E
  have hM : (∫ f, E f ∂μ) = 0 := integral_criticalRingLocalBrownianLaw_eval_zero 1
  have hV : variance (fun f ↦ E f) μ = 3/2 := by
    rw [← covariance_self E.continuous.measurable.aemeasurable]
    change cov[fun f : Segment ↦ f 1,fun f : Segment ↦ f 1;μ] = _
    rw [covariance_criticalRingLocalBrownianLaw_eval,min_self]
    norm_num
  change μ.map (fun f ↦ E f) = _
  rw [hE.map_eq_gaussianReal,hM,hV,gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply Subtype.ext
  change (((3/2:ℝ).toNNReal:ℝ)) = (Real.sqrt (3/2))^2
  rw [Real.coe_toNNReal _ (by norm_num),Real.sq_sqrt (by norm_num)]

theorem integrable_criticalRingLocalBrownianLaw_endpoint_abs_pow (p : ℕ) :
    Integrable (fun f : Segment ↦ |f 1|^p) (criticalRingLocalBrownianLaw : Measure Segment) := by
  let μ := (criticalRingLocalBrownianLaw : Measure Segment)
  let E : Segment →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (1:unitInterval)
  let _ : IsGaussian μ := isGaussian_criticalRingLocalBrownianLaw
  have hE : HasGaussianLaw (fun f ↦ E f) μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun E
  change Integrable (fun f ↦ |E f|^p) μ
  simpa only [Real.norm_eq_abs] using (hE.memLp (p := (p:ℝ≥0∞)) (by simp)).integrable_norm_pow'

theorem integral_criticalRingLocalBrownianLaw_endpoint_abs_pow (p : ℕ) :
    (∫ f, |f 1|^p ∂(criticalRingLocalBrownianLaw : Measure Segment)) =
      (Real.sqrt (3/2))^p*(∫ z, |z|^p ∂gaussianReal 0 1) := by
  let μ := (criticalRingLocalBrownianLaw : Measure Segment)
  let A (x : ℝ) := |x|^p
  let E (f : Segment) := f 1
  let s := Real.sqrt (3/2)
  have hA : Measurable A := (continuous_abs.fun_pow p).measurable
  have hE : Measurable E := (continuous_eval_const (1:unitInterval)).measurable
  have hs : Measurable (fun x : ℝ ↦ s*x) := (continuous_id.const_mul _).measurable
  change (∫ f, A (E f) ∂μ) = _
  rw [← integral_map hE.aemeasurable hA.aestronglyMeasurable,map_criticalRingLocalBrownianLaw_eval_one,
    integral_map hs.aemeasurable hA.aestronglyMeasurable]
  simp only [A,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,integral_const_mul,s]

theorem integrable_and_integral_centeredCircleMassZoomLimit_endpoint_abs_pow_mul
    (P : ProbabilityMeasure Profile) (a : ℝ) (t : UnitAddCircle) (p q : ℕ)
    (hN : Integrable (fun f : Profile ↦ ‖f‖^(p+q)) (P : Measure Profile)) :
    let S := ((centeredCircleMassZoomLimitLaw P a t).map Prod.snd : Measure (Segment × Segment))
    let G (w : Segment × Segment) := |w.1 1|^p*|w.2 1|^q
    Integrable G S ∧
      (∫ w, G w ∂S) = (∫ f, |a*Real.sqrt (3/2)*f t|^(p+q) ∂(P : Measure Profile))*
        ((∫ z, |z|^p ∂gaussianReal 0 1)*(∫ z, |z|^q ∂gaussianReal 0 1)) := by
  intro S G
  let μ := (P : Measure Profile)
  let ν := (criticalRingLocalBrownianLaw : Measure Segment)
  let T (w : Profile × (Segment × Segment)) : (Segment × Segment) :=
    ((a*w.1 t) • w.2.1,(a*w.1 t) • w.2.2)
  let A (f : Profile) := |a*f t|^(p+q)
  let D (j : ℕ) (f : Segment) := |f 1|^j
  have hG : Continuous G := (((continuous_eval_const (1:unitInterval)).comp continuous_fst).abs.fun_pow p).mul
    (((continuous_eval_const (1:unitInterval)).comp continuous_snd).abs.fun_pow q)
  have hT : Measurable T := by
    have hc : Continuous (fun w : Profile × (Segment × Segment) ↦ a*w.1 t) :=
      ((continuous_eval_const t).comp continuous_fst).const_mul a
    exact ((hc.smul (continuous_fst.comp continuous_snd)).prodMk
      (hc.smul (continuous_snd.comp continuous_snd))).measurable
  have hRead : S = (μ.prod (ν.prod ν)).map T := by
    simp only [S,centeredCircleMassZoomLimitLaw,ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd (by
      exact (measurable_fst.prodMk hT : Measurable (fun w ↦ (w.1,T w))))]
    rfl
  have hA : Integrable A μ := by
    have hc : Continuous A := ((continuous_eval_const t).const_mul a).abs.fun_pow _
    refine (hN.const_mul (|a|^(p+q))).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
    change ‖|a*f t|^(p+q)‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),abs_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t) _) (pow_nonneg (abs_nonneg _) _)
  have hEval : G ∘ T = fun w ↦ A w.1*(D p w.2.1*D q w.2.2) := by
    funext w
    change |(a*w.1 t)*w.2.1 1|^p*|(a*w.1 t)*w.2.2 1|^q = _
    simp only [A,D,abs_mul,mul_pow,pow_add]
    ring
  rw [hRead]
  refine ⟨(integrable_map_measure hG.measurable.aestronglyMeasurable hT.aemeasurable).mpr
    (hEval.symm ▸ hA.mul_prod ((integrable_criticalRingLocalBrownianLaw_endpoint_abs_pow p).mul_prod
      (integrable_criticalRingLocalBrownianLaw_endpoint_abs_pow q))),?_⟩
  rw [integral_map hT.aemeasurable hG.measurable.aestronglyMeasurable]
  change (∫ w, (G ∘ T) w ∂μ.prod (ν.prod ν)) = _
  rw [hEval,integral_prod_mul A (fun w : Segment × Segment ↦ D p w.1*D q w.2),
    integral_prod_mul (D p) (D q)]
  unfold D
  rw [integral_criticalRingLocalBrownianLaw_endpoint_abs_pow p,integral_criticalRingLocalBrownianLaw_endpoint_abs_pow q]
  let s := Real.sqrt (3/2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hE (f : Profile) : |a*Real.sqrt (3/2)*f t|^(p+q) = s^(p+q)*A f := by
    have he : a*Real.sqrt (3/2)*f t = s*(a*f t) := by unfold s; ring
    rw [he,abs_mul,abs_of_nonneg hs,mul_pow]
  simp_rw [hE,integral_const_mul,pow_add]
  change (∫ f, A f ∂μ)*(s^p*(∫ z, |z|^p ∂gaussianReal 0 1)*(s^q*(∫ z, |z|^q ∂gaussianReal 0 1))) =
    (s^p*s^q*(∫ f, A f ∂μ))*((∫ z, |z|^p ∂gaussianReal 0 1)*(∫ z, |z|^q ∂gaussianReal 0 1))
  ring

end NHBandPoisson
