module

public import NHBandPoisson.CriticalRingLocalBrownianLaw

/-! The two paths starting at the midpoint of Brownian motion,
rescaled by the square root of the half-length, are independent
and both have the original Brownian law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

def unitIntervalMidpoint : unitInterval := ⟨1/2,by norm_num,by norm_num⟩

def unitIntervalMidpointBranchTime (forward : Bool) : C(unitInterval, unitInterval) :=
  if forward then
    ⟨fun t ↦ ⟨(1+(t:ℝ))/2,by linarith only [t.2.1],by linarith only [t.2.2]⟩,
      ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _⟩
  else
    ⟨fun t ↦ ⟨(1-(t:ℝ))/2,by linarith only [t.2.2],by linarith only [t.2.1]⟩,
      ((continuous_const.sub continuous_subtype_val).div_const _).subtype_mk _⟩

theorem unitIntervalMidpointBranchTime_true (t : unitInterval) :
    (unitIntervalMidpointBranchTime true t:ℝ) = (1+(t:ℝ))/2 := rfl

theorem unitIntervalMidpointBranchTime_false (t : unitInterval) :
    (unitIntervalMidpointBranchTime false t:ℝ) = (1-(t:ℝ))/2 := rfl

def brownianMidpointBranch (forward : Bool) : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  Real.sqrt 2 • (ContinuousMap.compCLM ℝ ℝ (unitIntervalMidpointBranchTime forward)-
    (ContinuousLinearMap.const ℝ unitInterval).comp (ContinuousMap.evalCLM ℝ unitIntervalMidpoint))

theorem brownianMidpointBranch_apply (forward : Bool) (f : C(unitInterval, ℝ)) (t : unitInterval) :
    brownianMidpointBranch forward f t =
      Real.sqrt 2*(f (unitIntervalMidpointBranchTime forward t)-f unitIntervalMidpoint) := rfl

theorem covariance_brownianMidpointBranch_eval (a b : Bool) (s t : unitInterval) :
    let u := (unitIntervalMidpointBranchTime a s:ℝ)
    let v := (unitIntervalMidpointBranchTime b t:ℝ)
    let μ := (criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ))
    cov[fun f ↦ brownianMidpointBranch a f s,fun f ↦ brownianMidpointBranch b f t;μ] =
      3*(min u v-min u (1/2)-min (1/2) v+1/2) := by
  intro u v μ
  let _ : IsGaussian μ := isGaussian_criticalRingLocalBrownianLaw
  let X (w : unitInterval) (f : C(unitInterval, ℝ)) := f w
  let l := unitIntervalMidpointBranchTime a s
  let r := unitIntervalMidpointBranchTime b t
  let c := unitIntervalMidpoint
  have hX (w : unitInterval) : MemLp (X w) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
      (ContinuousMap.evalCLM ℝ w : C(unitInterval, ℝ) →L[ℝ] ℝ)).memLp_two
  simp_rw [brownianMidpointBranch_apply,covariance_const_mul_left,covariance_const_mul_right]
  change Real.sqrt 2*(Real.sqrt 2*cov[fun f ↦ X l f-X c f,fun f ↦ X r f-X c f;μ]) = _
  rw [covariance_fun_sub_fun_sub (hX l) (hX c) (hX r) (hX c)]
  have hCov (i j : unitInterval) : cov[X i,X j;μ] = (3/2)*min (i:ℝ) (j:ℝ) :=
    covariance_criticalRingLocalBrownianLaw_eval i j
  simp only [hCov,min_self]
  change Real.sqrt 2*(Real.sqrt 2*((3/2)*min u v-(3/2)*min u (1/2)-
    (3/2)*min (1/2) v+(3/2)*(1/2))) = _
  rw [← mul_assoc,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem map_brownianMidpointBranch (forward : Bool) :
    criticalRingLocalBrownianLaw.map (brownianMidpointBranch forward) = criticalRingLocalBrownianLaw := by
  let μ := (criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ))
  let A := brownianMidpointBranch forward
  let _ : IsGaussian μ := isGaussian_criticalRingLocalBrownianLaw
  let _ : IsGaussian ((criticalRingLocalBrownianLaw.map A : ProbabilityMeasure C(unitInterval, ℝ)) :
      Measure C(unitInterval, ℝ)) := ((IsGaussian.hasGaussianLaw_id (μ := μ)).map A).isGaussian_map
  have hI (t : unitInterval) : Integrable (fun f : C(unitInterval, ℝ) ↦ f t) μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
      (ContinuousMap.evalCLM ℝ t : C(unitInterval, ℝ) →L[ℝ] ℝ)).integrable
  apply probabilityMeasure_unitInterval_gaussian_eq_of_covariances
  · intro t
    change (∫ f, f t ∂μ.map A) = 0
    rw [integral_map A.continuous.measurable.aemeasurable (continuous_eval_const t).measurable.aestronglyMeasurable]
    change (∫ f, brownianMidpointBranch forward f t ∂μ) = 0
    simp only [brownianMidpointBranch_apply]
    have hM (u : unitInterval) : (∫ f, f u ∂μ) = 0 := integral_criticalRingLocalBrownianLaw_eval_zero u
    rw [integral_const_mul,integral_sub (hI (unitIntervalMidpointBranchTime forward t))
      (hI unitIntervalMidpoint),hM,hM,sub_self,mul_zero]
  · exact integral_criticalRingLocalBrownianLaw_eval_zero
  · intro s t
    change cov[fun f ↦ f s,fun f ↦ f t;μ.map A] = cov[fun f ↦ f s,fun f ↦ f t;μ]
    rw [covariance_map_fun (continuous_eval_const s).measurable.aestronglyMeasurable
      (continuous_eval_const t).measurable.aestronglyMeasurable A.continuous.measurable.aemeasurable]
    change cov[fun f ↦ brownianMidpointBranch forward f s,fun f ↦ brownianMidpointBranch forward f t;μ] = _
    rw [covariance_brownianMidpointBranch_eval,covariance_criticalRingLocalBrownianLaw_eval]
    rcases le_total (s:ℝ) (t:ℝ) with hst | hts <;> cases forward
    · rw [unitIntervalMidpointBranchTime_false,unitIntervalMidpointBranchTime_false,
        min_eq_right (by linarith only [hst]),min_eq_left (by linarith only [s.2.1]),
        min_eq_right (by linarith only [t.2.1]),min_eq_left hst]
      ring
    · rw [unitIntervalMidpointBranchTime_true,unitIntervalMidpointBranchTime_true,
        min_eq_left (by linarith only [hst]),min_eq_right (by linarith only [s.2.1]),
        min_eq_left (by linarith only [t.2.1]),min_eq_left hst]
      ring
    · rw [unitIntervalMidpointBranchTime_false,unitIntervalMidpointBranchTime_false,
        min_eq_left (by linarith only [hts]),min_eq_left (by linarith only [s.2.1]),
        min_eq_right (by linarith only [t.2.1]),min_eq_right hts]
      ring
    · rw [unitIntervalMidpointBranchTime_true,unitIntervalMidpointBranchTime_true,
        min_eq_right (by linarith only [hts]),min_eq_right (by linarith only [s.2.1]),
        min_eq_left (by linarith only [t.2.1]),min_eq_right hts]
      ring

theorem indepFun_brownianMidpointBranches :
    IndepFun (brownianMidpointBranch true) (brownianMidpointBranch false)
      (criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ)) := by
  let μ := (criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ))
  let _ : IsGaussian μ := isGaussian_criticalRingLocalBrownianLaw
  apply indepFun_gaussian_unitIntervalPaths_of_covariance_eval_zero
  intro s t
  rw [covariance_brownianMidpointBranch_eval,unitIntervalMidpointBranchTime_true,
    unitIntervalMidpointBranchTime_false,min_eq_right (by linarith only [s.2.1,t.2.1]),
    min_eq_right (by linarith only [s.2.1]),min_eq_right (by linarith only [t.2.1])]
  ring

theorem map_brownianMidpointBranches :
    criticalRingLocalBrownianLaw.map (fun f ↦
      (brownianMidpointBranch true f,brownianMidpointBranch false f)) =
      criticalRingLocalBrownianLaw.prod criticalRingLocalBrownianLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  have h := indepFun_brownianMidpointBranches.map_prod_eq_prod_map_map
    (brownianMidpointBranch true).continuous.measurable.aemeasurable
    (brownianMidpointBranch false).continuous.measurable.aemeasurable
  change _ = Measure.prod (criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ))
    (criticalRingLocalBrownianLaw : Measure C(unitInterval, ℝ))
  rw [ProbabilityMeasure.toMeasure_map,h]
  exact congrArg₂ Measure.prod (congrArg ProbabilityMeasure.toMeasure (map_brownianMidpointBranch true))
    (congrArg ProbabilityMeasure.toMeasure (map_brownianMidpointBranch false))

end NHBandPoisson
