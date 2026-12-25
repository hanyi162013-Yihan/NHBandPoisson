module

public import NHBandPoisson.CrossoverSchurDeterminantIntegration

/-! Absolute integrability and complex integral convergence for weighted
determinant tests on an exhaustion of the strict entries. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace NHBandPoisson

def crossoverCenterNormClip (r : ℝ) (hr : 0<r) : ℂ→ᵇℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ (‖crossoverComplexClip r hr z‖:ℂ))
    (Complex.continuous_ofReal.comp (crossoverComplexClip r hr).continuous.norm)
    r (fun z ↦ by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hr.le _))

theorem crossoverCenterNormClip_apply {r : ℝ} (hr : 0<r) (z : ℂ) :
    crossoverCenterNormClip r hr z = (min r ‖z‖:ℝ) := by
  change ((‖crossoverComplexClip r hr z‖:ℝ):ℂ)=_
  congr 1
  by_cases h : ‖z‖≤r
  · rw [crossoverComplexClip_eq_self_of_norm_le hr h,min_eq_right h]
  · have h' := le_of_not_ge h
    change ‖(r/max r ‖z‖) • z‖=_
    rw [norm_smul,max_eq_right h',Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
      div_mul_cancel₀ _ (hr.trans_le h').ne',min_eq_left h']

theorem uniformContinuous_crossoverCenterNormClip {r : ℝ} (hr : 0<r) :
    UniformContinuous (crossoverCenterNormClip r hr) := by
  change UniformContinuous (Complex.ofReal ∘ (norm : ℂ→ℝ) ∘ (crossoverComplexClip r hr : ℂ→ℂ))
  have h : UniformContinuous (norm : ℂ→ℝ) := @uniformContinuous_norm ℂ _
  exact Complex.isometry_ofReal.uniformContinuous.comp (h.comp (uniformContinuous_crossoverComplexClip hr))

theorem integrable_weightedCrossoverDeterminant_of_normClip
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w D : X→ℂ} (hw : Measurable w) (hD : Measurable D)
    (S : ℕ→Set X) (hS : ∀ j,MeasurableSet (S j))
    (hExhaust : ∀ x,∀ᶠ j in atTop,x∈S j)
    (R : ℕ→ℝ) (_hR : ∀ j,0<R j) (hRinf : Tendsto R atTop atTop)
    {C : ℝ≥0∞} (hC : C≠⊤)
    (hBound : ∀ j, (∫⁻ x in S j,ENNReal.ofReal (‖w x‖*min (R j) ‖D x‖) ∂μ)≤C) :
    Integrable (fun x ↦ w x*D x) μ := by
  let g (j : ℕ) := (S j).indicator (fun x ↦ ENNReal.ofReal (‖w x‖*min (R j) ‖D x‖))
  have hg (j : ℕ) : Measurable (g j) :=
    ((hw.norm.mul (measurable_const.min hD.norm)).ennreal_ofReal).indicator (hS j)
  have hL (x : X) : liminf (fun j ↦ g j x) atTop = ENNReal.ofReal ‖w x*D x‖ := by
    calc
      _ = liminf (fun _ : ℕ ↦ ENNReal.ofReal ‖w x*D x‖) atTop := by
        apply liminf_congr
        filter_upwards [hExhaust x,hRinf.eventually_ge_atTop ‖D x‖] with j hj hj'
        simp only [g,indicator_of_mem hj,min_eq_right hj',norm_mul]
      _ = _ := liminf_const _
  refine ⟨(hw.mul hD).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [← hL]
  refine (lintegral_liminf_le hg).trans_lt ?_
  have hBound' (j : ℕ) : (∫⁻ x,g j x ∂μ)≤C := by
    rw [show g j = _ from rfl,lintegral_indicator (hS j)]
    exact hBound j
  exact ((liminf_le_limsup (f:=atTop)).trans (limsup_le_of_le (h := .of_forall hBound'))).trans_lt hC.lt_top

theorem tendsto_integral_weightedCrossoverDeterminant_clip_exhaustion
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w D : X→ℂ} (hw : Measurable w) (hD : Measurable D)
    (S : ℕ→Set X) (hS : ∀ j,MeasurableSet (S j))
    (hExhaust : ∀ x,∀ᶠ j in atTop,x∈S j)
    (R : ℕ→ℝ) (hR : ∀ j,0<R j) (hRinf : Tendsto R atTop atTop)
    (hInt : Integrable (fun x ↦ w x*D x) μ) :
    Tendsto (fun j ↦ ∫ x in S j,w x*crossoverComplexClip (R j) (hR j) (D x) ∂μ)
      atTop (𝓝 (∫ x,w x*D x ∂μ)) := by
  let f (j : ℕ) := (S j).indicator (fun x ↦ w x*crossoverComplexClip (R j) (hR j) (D x))
  have hM (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    ((hw.mul ((crossoverComplexClip (R j) (hR j)).continuous.measurable.comp hD)).indicator
      (hS j)).aestronglyMeasurable
  have hDom (j : ℕ) : ∀ᵐ x ∂μ, ‖f j x‖≤‖w x*D x‖ := .of_forall fun x ↦ by
    by_cases hx : x∈S j
    · simp only [f,indicator_of_mem hx,norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_crossoverComplexClip_le (hR j) (D x)) (norm_nonneg _)
    · simp only [f,indicator_of_notMem hx,norm_zero,norm_nonneg]
  have hPt : ∀ᵐ x ∂μ, Tendsto (fun j ↦ f j x) atTop (𝓝 (w x*D x)) := .of_forall fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hExhaust x,hRinf.eventually_ge_atTop ‖D x‖] with j hj hj'
    simp only [f,indicator_of_mem hj,crossoverComplexClip_eq_self_of_norm_le (hR j) hj']
  refine (tendsto_integral_of_dominated_convergence _ hM hInt.norm hDom hPt).congr fun j ↦ ?_
  exact integral_indicator (hS j)

end NHBandPoisson
