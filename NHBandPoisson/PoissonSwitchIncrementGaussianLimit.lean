module

public import NHBandPoisson.PoissonSwitchGaussianLimit

/-! A macroscopic interval of length t has a Gaussian switch-count
increment with variance t times the stationary variance rate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem map_law_poissonSwitchCountRealBetween_translate (a b : ℝ) :
    law.map (poissonSwitchCountRealBetween a b) = law.map (poissonLineSwitchCountReal (b-a)) := by
  have h := map_law_poissonLineSwitchCount_Ioo_translate a (b-a)
  rw [show a+(b-a) = b by ring] at h
  change law.map (ENNReal.toReal ∘ poissonLineSwitchCount (Ioo a b)) =
    law.map (ENNReal.toReal ∘ poissonLineSwitchCount (Ioo 0 (b-a)))
  rw [← Measure.map_map ENNReal.measurable_toReal (measurable_poissonLineSwitchCount measurableSet_Ioo),
    ← Measure.map_map ENNReal.measurable_toReal (measurable_poissonLineSwitchCount measurableSet_Ioo),h]

theorem integral_poissonSwitchCountRealBetween {a b : ℝ} (hab : a ≤ b) :
    (∫ p, poissonSwitchCountRealBetween a b p ∂law) = (4/Real.pi)*(b-a) := by
  have hx := integral_map (μ:=law) (measurable_poissonSwitchCountRealBetween a b).aemeasurable
    (f:=id) measurable_id.aestronglyMeasurable
  have hy := integral_map (μ:=law) ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal.aemeasurable :
    AEMeasurable (poissonLineSwitchCountReal (b-a)) law) (f:=id) measurable_id.aestronglyMeasurable
  rw [map_law_poissonSwitchCountRealBetween_translate] at hx
  simp only [id_eq] at hx hy
  change (∫ x, x ∂law.map (poissonLineSwitchCountReal (b-a))) =
    ∫ p, poissonLineSwitchCountReal (b-a) p ∂law at hy
  exact hx.symm.trans (hy.trans (integral_poissonLineSwitchCountReal (sub_nonneg.mpr hab)))

def poissonSwitchIncrementScaled (a b r : ℝ) (p : State) : ℝ :=
  (Real.sqrt r)⁻¹*poissonSwitchCountRealBetween (a*r) (b*r) p

theorem measurable_poissonSwitchIncrementScaled (a b r : ℝ) :
    Measurable (poissonSwitchIncrementScaled a b r) :=
  (measurable_poissonSwitchCountRealBetween _ _).const_mul _

def poissonCenteredSwitchIncrement (a b r : ℝ) : State → ℝ :=
  centeredObservation law (poissonSwitchIncrementScaled a b r)

theorem measurable_poissonCenteredSwitchIncrement (a b r : ℝ) :
    Measurable (poissonCenteredSwitchIncrement a b r) :=
  measurable_centeredObservation (measurable_poissonSwitchIncrementScaled a b r)

theorem poissonCenteredSwitchIncrement_eq {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) (p : State) :
    poissonCenteredSwitchIncrement a b r p =
      (poissonSwitchCountRealBetween (a*r) (b*r) p-(4/Real.pi)*((b-a)*r))/Real.sqrt r := by
  simp only [poissonCenteredSwitchIncrement,centeredObservation,poissonSwitchIncrementScaled,integral_const_mul,
    integral_poissonSwitchCountRealBetween (mul_le_mul_of_nonneg_right hab hr),← mul_sub,div_eq_inv_mul,sub_mul]

def poissonCenteredSwitchIncrementLaw (a b r : ℝ) : ProbabilityMeasure ℝ :=
  observationLaw law (measurable_poissonCenteredSwitchIncrement a b r)

def poissonSwitchIncrementGaussianLimitLaw (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (t*poissonSwitchVarianceRate).toNNReal,inferInstance⟩

theorem tendsto_poissonCenteredSwitchIncrementLaw {a b : ℝ} (hab : a ≤ b) :
    Tendsto (poissonCenteredSwitchIncrementLaw a b) atTop (𝓝 (poissonSwitchIncrementGaussianLimitLaw (b-a))) := by
  rcases hab.eq_or_lt with hEq | hLt
  · subst b
    have he (r : ℝ) : poissonCenteredSwitchIncrement a a r = fun _ ↦ 0 := by
      funext p
      simp [poissonCenteredSwitchIncrement,poissonSwitchIncrementScaled,poissonSwitchCountRealBetween,
        poissonLineSwitchCount,centeredObservation]
    have h (r : ℝ) : poissonCenteredSwitchIncrementLaw a a r = poissonSwitchIncrementGaussianLimitLaw (a-a) := by
      apply ProbabilityMeasure.toMeasure_injective
      change law.map (poissonCenteredSwitchIncrement a a r) = gaussianReal 0 ((a-a)*poissonSwitchVarianceRate).toNNReal
      rw [he]
      simp [gaussianReal_zero_var]
    exact tendsto_const_nhds.congr (fun r ↦ (h r).symm)
  let t := b-a
  have ht : 0 < t := sub_pos.mpr hLt
  let f (x : ℝ) := Real.sqrt t*x
  have hf : Continuous f := continuous_const.mul continuous_id
  have hT : Tendsto (fun r : ℝ ↦ t*r) atTop atTop := tendsto_id.const_mul_atTop ht
  have hGauss : poissonSwitchGaussianLimitLaw.map f = poissonSwitchIncrementGaussianLimitLaw t := by
    apply ProbabilityMeasure.toMeasure_injective
    change (gaussianReal 0 poissonSwitchVarianceRate.toNNReal).map f =
      gaussianReal 0 (t*poissonSwitchVarianceRate).toNNReal
    rw [show f = (Real.sqrt t*·) from rfl,gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_mk,Real.sq_sqrt ht.le,
      Real.coe_toNNReal _ poissonSwitchVarianceRate_nonneg,
      Real.coe_toNNReal _ (mul_nonneg ht.le poissonSwitchVarianceRate_nonneg)]
  have h := (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp
    (tendsto_poissonCenteredSwitchCountLaw.comp hT)
  rw [hGauss] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  apply ProbabilityMeasure.toMeasure_injective
  let F (x : ℝ) := (x-(4/Real.pi)*(t*r))/Real.sqrt r
  have hF : Measurable F := (measurable_id.sub_const _).div_const _
  have hRead : poissonCenteredSwitchIncrement a b r = F ∘ poissonSwitchCountRealBetween (a*r) (b*r) := by
    funext p
    exact poissonCenteredSwitchIncrement_eq hab hr.le p
  have hLen : b*r-a*r=t*r := by dsimp [t]; ring
  have hRead' : f ∘ poissonCenteredSwitchCount (t*r) = F ∘ poissonLineSwitchCountReal (t*r) := by
    funext p
    rw [Function.comp_apply,poissonCenteredSwitchCount_eq (mul_nonneg ht.le hr.le),Real.sqrt_mul ht.le]
    dsimp [f,F]
    field_simp [(Real.sqrt_pos.mpr ht).ne',(Real.sqrt_pos.mpr hr).ne']
  change (law.map (poissonCenteredSwitchCount (t*r))).map f = law.map (poissonCenteredSwitchIncrement a b r)
  rw [Measure.map_map hf.measurable (measurable_poissonCenteredSwitchCount _),hRead',
    ← Measure.map_map hF (by exact (measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal),hRead,
    ← Measure.map_map hF (measurable_poissonSwitchCountRealBetween _ _),
    map_law_poissonSwitchCountRealBetween_translate,hLen]

end NHBandPoisson.PlanarPoissonSample
