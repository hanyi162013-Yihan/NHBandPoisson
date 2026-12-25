module

public import NHBandPoisson.CriticalRingBridgeRefresh
public import NHBandPoisson.GaussianContinuousPathComparison

/-! Cut the pinned Gaussian bridge at a positive lag. The part to
the right of the cut, after subtraction of its linear interpolation,
is independent of the initial segment and the height at the cut. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology

namespace NHBandPoisson

local notation "Q" => quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one

theorem covariance_criticalRingReferenceBridge_eval (s t : unitInterval) :
    cov[fun f : C(unitInterval, ℝ) ↦ f s,fun f ↦ f t;(Q : Measure C(unitInterval, ℝ))] =
      (3/2)*unitIntervalBridgeCovarianceKernel (s:ℝ) (t:ℝ) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  have hM (u : unitInterval) : MemLp (fun f : C(unitInterval, ℝ) ↦ f u) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
      (ContinuousMap.evalCLM ℝ u : C(unitInterval, ℝ) →L[ℝ] ℝ)).memLp_two
  rw [covariance_eq_sub (hM s) (hM t),integral_criticalRingReferenceBridge_eval_zero s,
    integral_criticalRingReferenceBridge_eval_zero t,mul_zero,sub_zero]
  exact integral_criticalRingReferenceBridge_eval_mul_eval s t

def unitIntervalMaxTime (h : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun t ↦ max t h,continuous_id.max continuous_const⟩

def unitIntervalScaledTime (h : unitInterval) : C(unitInterval, unitInterval) :=
  ⟨fun t ↦ ⟨(h:ℝ)*(t:ℝ),
    mul_nonneg h.2.1 t.2.1,(mul_le_of_le_one_right h.2.1 t.2.2).trans h.2.2⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

theorem unitIntervalScaledTime_le (h t : unitInterval) : unitIntervalScaledTime h t ≤ h :=
  mul_le_of_le_one_right h.2.1 t.2.2

theorem criticalRingBridgeRegressionDirection_left {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) (t : unitInterval) (ht : t ≤ h) :
    criticalRingBridgeRegressionDirection h t = (t:ℝ)/(h:ℝ) := by
  rw [criticalRingBridgeRegressionDirection_apply]
  unfold unitIntervalBridgeCovarianceKernel
  rw [min_eq_right (show (t:ℝ) ≤ h from ht)]
  field_simp [h₀.ne',sub_ne_zero.mpr (ne_of_gt h₁)]

theorem criticalRingBridgeRegressionDirection_right {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) (t : unitInterval) (ht : h ≤ t) :
    criticalRingBridgeRegressionDirection h t = (1-(t:ℝ))/(1-(h:ℝ)) := by
  rw [criticalRingBridgeRegressionDirection_apply]
  unfold unitIntervalBridgeCovarianceKernel
  rw [min_eq_left (show (h:ℝ) ≤ t from ht)]
  field_simp [h₀.ne',sub_ne_zero.mpr (ne_of_gt h₁)]

theorem criticalRingBridgeRegressionDirection_at_cut {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) : criticalRingBridgeRegressionDirection h h = 1 := by
  rw [criticalRingBridgeRegressionDirection_left h₀ h₁ _ le_rfl,div_self h₀.ne']

def criticalRingBridgeRetained (h : unitInterval) : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  (ContinuousMap.compCLM ℝ ℝ (unitIntervalMaxTime h)).comp
    (gaussianScalarCoordinateResidual (Q : Measure C(unitInterval, ℝ)) (ContinuousMap.evalCLM ℝ h))

def criticalRingBridgeInitialPart (h : unitInterval) : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  ContinuousLinearMap.id ℝ _ - criticalRingBridgeRetained h

theorem criticalRingBridgeRetained_apply (h : unitInterval) (f : C(unitInterval, ℝ)) (t : unitInterval) :
    criticalRingBridgeRetained h f t = f (max t h)-f h*criticalRingBridgeRegressionDirection h (max t h) := rfl

theorem criticalRingBridgeRetained_left {h : unitInterval} (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1)
    (f : C(unitInterval, ℝ)) (t : unitInterval) (ht : t ≤ h) : criticalRingBridgeRetained h f t = 0 := by
  rw [criticalRingBridgeRetained_apply,max_eq_right ht,criticalRingBridgeRegressionDirection_at_cut h₀ h₁,
    mul_one,sub_self]

theorem criticalRingBridgeInitialPart_left {h : unitInterval} (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1)
    (f : C(unitInterval, ℝ)) (t : unitInterval) (ht : t ≤ h) :
    criticalRingBridgeInitialPart h f t = f t := by
  change f t-criticalRingBridgeRetained h f t = f t
  rw [criticalRingBridgeRetained_left h₀ h₁ f t ht,sub_zero]

theorem criticalRingBridgeInitialPart_right (h : unitInterval)
    (f : C(unitInterval, ℝ)) (t : unitInterval) (ht : h ≤ t) :
    criticalRingBridgeInitialPart h f t = f h*criticalRingBridgeRegressionDirection h t := by
  change f t-criticalRingBridgeRetained h f t = _
  rw [criticalRingBridgeRetained_apply,max_eq_left ht,sub_sub_cancel]

theorem indepFun_criticalRingBridgeRetained_initialPart {h : unitInterval}
    (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1) :
    IndepFun (criticalRingBridgeRetained h) (criticalRingBridgeInitialPart h)
      (Q : Measure C(unitInterval, ℝ)) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  let X (s : unitInterval) (f : C(unitInterval, ℝ)) := f s
  have hM (s : unitInterval) : MemLp (X s) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
      (ContinuousMap.evalCLM ℝ s : C(unitInterval, ℝ) →L[ℝ] ℝ)).memLp_two
  apply indepFun_gaussian_unitIntervalPaths_of_covariance_eval_zero
  intro s t
  let u := max s h
  let g := criticalRingBridgeRegressionDirection h u
  let F (f : C(unitInterval, ℝ)) := criticalRingBridgeRetained h f s
  have hCov (v : unitInterval) (hv : v ≤ h) : cov[F,X v;μ] = 0 := by
    have hFu : F = fun f ↦ X u f-g*X h f := by
      funext f
      change f (max s h)-f h*criticalRingBridgeRegressionDirection h (max s h) = _
      rw [mul_comm (f h)]
    rw [hFu,covariance_fun_sub_left (hM u) ((hM h).const_mul g) (hM v),covariance_const_mul_left]
    change (cov[fun f ↦ f u,fun f ↦ f v;μ])-g*cov[fun f ↦ f h,fun f ↦ f v;μ] = 0
    rw [covariance_criticalRingReferenceBridge_eval,covariance_criticalRingReferenceBridge_eval]
    unfold g
    have hu : h ≤ u := le_max_right _ _
    rw [criticalRingBridgeRegressionDirection_right h₀ h₁ u hu]
    unfold unitIntervalBridgeCovarianceKernel
    rw [min_eq_right (show (v:ℝ) ≤ u from hv.trans hu),min_eq_right (show (v:ℝ) ≤ h from hv)]
    field_simp [sub_ne_zero.mpr (ne_of_gt h₁)]
    ring
  rcases le_total t h with ht | ht
  · change cov[F,fun f ↦ criticalRingBridgeInitialPart h f t;μ] = 0
    simp_rw [criticalRingBridgeInitialPart_left h₀ h₁ _ t ht]
    exact hCov t ht
  · change cov[F,fun f ↦ criticalRingBridgeInitialPart h f t;μ] = 0
    simp_rw [criticalRingBridgeInitialPart_right h _ t ht,covariance_mul_const_right]
    change cov[F,X h;μ]*criticalRingBridgeRegressionDirection h t = 0
    rw [hCov h le_rfl,zero_mul]

def criticalRingBridgeZoomResidual (h : unitInterval) : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  ((Real.sqrt (h:ℝ))⁻¹ : ℝ) • (ContinuousMap.compCLM ℝ ℝ (unitIntervalScaledTime h)).comp
    (gaussianScalarCoordinateResidual (Q : Measure C(unitInterval, ℝ)) (ContinuousMap.evalCLM ℝ h))

theorem criticalRingBridgeZoomResidual_apply {h : unitInterval} (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1)
    (f : C(unitInterval, ℝ)) (t : unitInterval) :
    criticalRingBridgeZoomResidual h f t =
      (Real.sqrt (h:ℝ))⁻¹*(f (unitIntervalScaledTime h t)-(t:ℝ)*f h) := by
  have hG : criticalRingBridgeRegressionDirection h (unitIntervalScaledTime h t) = (t:ℝ) := by
    rw [criticalRingBridgeRegressionDirection_left h₀ h₁ _ (unitIntervalScaledTime_le h t)]
    change (h:ℝ)*(t:ℝ)/(h:ℝ) = t
    field_simp [h₀.ne']
  change (Real.sqrt (h:ℝ))⁻¹*(f (unitIntervalScaledTime h t)-
    f h*criticalRingBridgeRegressionDirection h (unitIntervalScaledTime h t)) = _
  rw [hG,mul_comm (f h)]

theorem criticalRingBridgeZoomResidual_at_one {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) (f : C(unitInterval, ℝ)) : criticalRingBridgeZoomResidual h f 1 = 0 := by
  rw [criticalRingBridgeZoomResidual_apply h₀ h₁]
  have hH : unitIntervalScaledTime h 1 = h := Subtype.ext (by change (h:ℝ)*1 = h; ring)
  rw [hH]
  change (Real.sqrt (h:ℝ))⁻¹*(f h-1*f h) = 0
  rw [one_mul,sub_self,mul_zero]

theorem map_criticalRingBridgeZoomResidual {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) : (Q).map (criticalRingBridgeZoomResidual h) = Q := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  let D := criticalRingBridgeZoomResidual h
  let P := (Q).map D
  let _ : IsGaussian (P : Measure C(unitInterval, ℝ)) :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map D).isGaussian_map
  let X (s : unitInterval) (f : C(unitInterval, ℝ)) := f s
  let T := unitIntervalScaledTime h
  have hM (s : unitInterval) : MemLp (X s) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
      (ContinuousMap.evalCLM ℝ s : C(unitInterval, ℝ) →L[ℝ] ℝ)).memLp_two
  have hE (s : unitInterval) : (∫ f, X s f ∂μ) = 0 := integral_criticalRingReferenceBridge_eval_zero s
  apply probabilityMeasure_unitInterval_gaussian_eq_of_covariances
  · intro s
    change (∫ f, f s ∂μ.map D) = 0
    rw [integral_map D.continuous.measurable.aemeasurable (continuous_eval_const s).measurable.aestronglyMeasurable]
    change (∫ f, criticalRingBridgeZoomResidual h f s ∂μ) = 0
    simp_rw [criticalRingBridgeZoomResidual_apply h₀ h₁,integral_const_mul]
    change (Real.sqrt (h:ℝ))⁻¹*(∫ f, X (T s) f-(s:ℝ)*X h f ∂μ) = 0
    rw [integral_sub ((hM (T s)).integrable (by norm_num)) (((hM h).const_mul (s:ℝ)).integrable (by norm_num)),
      integral_const_mul,
      hE,hE,mul_zero,sub_zero,mul_zero]
  · exact integral_criticalRingReferenceBridge_eval_zero
  · intro s t
    change cov[fun f ↦ f s,fun f ↦ f t;μ.map D] = cov[fun f ↦ f s,fun f ↦ f t;μ]
    rw [covariance_map_fun (continuous_eval_const s).measurable.aestronglyMeasurable
      (continuous_eval_const t).measurable.aestronglyMeasurable D.continuous.measurable.aemeasurable]
    change cov[fun f ↦ D f s,fun f ↦ D f t;μ] = _
    simp_rw [show ∀ f u, D f u =
        (Real.sqrt (h:ℝ))⁻¹*(X (T u) f-(u:ℝ)*X h f) from criticalRingBridgeZoomResidual_apply h₀ h₁,
      covariance_const_mul_left,covariance_const_mul_right]
    have hCore : cov[fun f ↦ X (T s) f-(s:ℝ)*X h f,fun f ↦ X (T t) f-(t:ℝ)*X h f;μ] =
        (h:ℝ)*((3/2)*unitIntervalBridgeCovarianceKernel (s:ℝ) (t:ℝ)) := by
      have hDiff : MemLp (fun f ↦ X (T t) f-(t:ℝ)*X h f) 2 μ :=
        (hM (T t)).sub ((hM h).const_mul (t:ℝ))
      rw [covariance_fun_sub_left (hM (T s)) ((hM h).const_mul (s:ℝ)) hDiff,
        covariance_const_mul_left,
        covariance_fun_sub_right (hM (T s)) (hM (T t)) ((hM h).const_mul (t:ℝ)),
        covariance_fun_sub_right (hM h) (hM (T t)) ((hM h).const_mul (t:ℝ))]
      have hCov (u v : unitInterval) : cov[X u,X v;μ] =
          (3/2)*unitIntervalBridgeCovarianceKernel (u:ℝ) (v:ℝ) :=
        covariance_criticalRingReferenceBridge_eval u v
      simp only [covariance_const_mul_right,hCov,unitIntervalBridgeCovarianceKernel,min_self]
      have hT (u : unitInterval) : (T u:ℝ) = (h:ℝ)*(u:ℝ) := rfl
      have hLe (u : unitInterval) : (T u:ℝ) ≤ h := unitIntervalScaledTime_le h u
      rw [min_eq_left (hLe s),min_eq_right (hLe t),hT s,hT t,← mul_min_of_nonneg _ _ h₀.le]
      ring
    rw [hCore,covariance_criticalRingReferenceBridge_eval]
    let r := Real.sqrt (h:ℝ)
    have hSq : r*r = (h:ℝ) := by rw [← pow_two]; exact Real.sq_sqrt h₀.le
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr h₀).ne'
    let H := (3/2)*unitIntervalBridgeCovarianceKernel (s:ℝ) (t:ℝ)
    change r⁻¹*(r⁻¹*((h:ℝ)*H)) = H
    calc
      _ = ((h:ℝ)*H)/(r*r) := by field_simp [hr]
      _ = _ := by rw [hSq]; field_simp [h₀.ne']

end NHBandPoisson
