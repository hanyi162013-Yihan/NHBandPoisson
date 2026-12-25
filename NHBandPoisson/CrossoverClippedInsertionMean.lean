module

public import NHBandPoisson.CrossoverSchurDeterminantIntegration

/-! Truncating a finite insertion at a radius containing its limiting
path weight preserves convergence in absolute mean. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace NHBandPoisson

theorem norm_crossoverComplexClip_le_radius {r : ℝ} (hr : 0<r) (z : ℂ) :
    ‖crossoverComplexClip r hr z‖≤r := by
  change ‖(r/max r ‖z‖) • z‖≤r
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr.le (hr.le.trans (le_max_left _ _))),div_mul_eq_mul_div]
  exact (div_le_iff₀ (hr.trans_le (le_max_left _ _))).mpr
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le)

theorem tendsto_integral_norm_crossoverComplexClip_sub_of_mean
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (f g : ∀ n,Ω n→ℂ)
    (hf : ∀ n,Measurable (f n)) (hg : ∀ n,Measurable (g n))
    {r : ℝ} (hr : 0<r) (hG : ∀ n z,‖g n z‖≤r)
    (hI : ∀ᶠ n in atTop,Integrable (fun z ↦ ‖f n z-g n z‖) (μ n))
    (hMean : Tendsto (fun n ↦ ∫ z,‖f n z-g n z‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z,‖crossoverComplexClip r hr (f n z)-g n z‖ ∂μ n) atTop (𝓝 0) := by
  let clip := crossoverComplexClip r hr
  have hBound n z : ‖clip (f n z)-g n z‖≤(2:ℝ)*‖f n z-g n z‖ := by
    have h := (lipschitzWith_crossoverComplexClip hr).dist_le_mul (f n z) (g n z)
    rw [dist_eq_norm,dist_eq_norm,crossoverComplexClip_eq_self_of_norm_le hr (hG n z)] at h
    exact h
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hMean.const_mul 2)
  filter_upwards [hI] with n hn
  have hM : Measurable (fun z ↦ ‖clip (f n z)-g n z‖) :=
    ((clip.continuous.measurable.comp (hf n)).sub (hg n)).norm
  have hInt : Integrable (fun z ↦ ‖clip (f n z)-g n z‖) (μ n) :=
    (hn.const_mul 2).mono' hM.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hBound n z)
  exact (integral_mono hInt (hn.const_mul 2) (hBound n)).trans_eq (integral_const_mul _ _)

set_option maxHeartbeats 4400000 in
theorem tendsto_integral_norm_crossoverComplexClip_restricted_sub_of_weighted_mean
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (w : ∀ n,Ω n→ℝ) (hw : ∀ n,Measurable (w n))
    (hW₀ : ∀ n u,0≤w n u) (hW : ∀ᶠ n in atTop,Integrable (w n) (μ n))
    (C : ∀ n,Set (Ω n)) (hC : ∀ n,MeasurableSet (C n)) (f g : ∀ n,Ω n→ℂ)
    (hf : ∀ n,Measurable (f n)) (hg : ∀ n,Measurable (g n))
    {r : ℝ} (hr : 0<r) (hG : ∀ n u,‖g n u‖≤r)
    (hI : ∀ᶠ n in atTop,Integrable (fun u ↦ w n u*‖(C n).indicator (fun v ↦ f n v-g n v) u‖) (μ n))
    (hMean : Tendsto (fun n ↦ ∫ u,w n u*‖(C n).indicator (fun v ↦ f n v-g n v) u‖ ∂μ n) atTop (𝓝 0))
    (hTail : Tendsto (fun n ↦ ∫ u in (C n)ᶜ,w n u ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ u,‖(C n).indicator (fun v ↦ crossoverComplexClip r hr (f n v)) u-g n u‖
      ∂(μ n).withDensity (fun u ↦ ENNReal.ofReal (w n u))) atTop (𝓝 0) := by
  let H n (u : Ω n) := ‖(C n).indicator (fun v ↦ crossoverComplexClip r hr (f n v)) u-g n u‖
  let E n (u : Ω n) := w n u*‖(C n).indicator (fun v ↦ f n v-g n v) u‖
  let W n (u : Ω n) := (C n)ᶜ.indicator (w n) u
  have hBound (n : ℕ) (u : Ω n) : w n u*H n u≤2*E n u+r*W n u := by
    by_cases hu : u∈C n
    · have hOff : u∉(C n)ᶜ := fun h ↦ h hu
      have h := (lipschitzWith_crossoverComplexClip hr).dist_le_mul (f n u) (g n u)
      rw [dist_eq_norm,dist_eq_norm,crossoverComplexClip_eq_self_of_norm_le hr (hG n u)] at h
      simp only [H,E,W,indicator_of_mem hu,indicator_of_notMem hOff,mul_zero,add_zero]
      exact (mul_le_mul_of_nonneg_left h (hW₀ n u)).trans_eq (by norm_num; ring)
    · have hOff : u∈(C n)ᶜ := hu
      simp only [H,E,W,indicator_of_notMem hu,indicator_of_mem hOff,norm_zero,mul_zero,zero_sub,norm_neg,zero_add]
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left (hG n u) (hW₀ n u)
  have hLim := (hMean.const_mul (2:ℝ)).add (hTail.const_mul r)
  simp only [mul_zero,add_zero] at hLim
  have hPre : Tendsto (fun n ↦ ∫ u,w n u*H n u ∂μ n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun u ↦ mul_nonneg (hW₀ _ u) (norm_nonneg _)) ?_ hLim
    filter_upwards [hI,hW] with n hEn hWn
    have he : Integrable (E n) (μ n) := hEn
    have hw' : Integrable (W n) (μ n) := hWn.indicator (hC n).compl
    have hH : Measurable (H n) :=
      ((((crossoverComplexClip r hr).continuous.measurable.comp (hf n)).indicator (hC n)).sub (hg n)).norm
    have hF : Integrable (fun u ↦ w n u*H n u) (μ n) :=
      ((he.const_mul 2).add (hw'.const_mul r)).mono' ((hw n).mul hH).aestronglyMeasurable
        (.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hW₀ n u) (norm_nonneg _))]
          exact hBound n u)
    refine (integral_mono hF ((he.const_mul 2).add (hw'.const_mul r)) (hBound n)).trans_eq ?_
    change (∫ u,2*E n u+r*W n u ∂μ n)=_
    rw [integral_add (he.const_mul 2) (hw'.const_mul r),integral_const_mul,integral_const_mul,
      show (∫ u,W n u ∂μ n)=∫ u in (C n)ᶜ,w n u ∂μ n from integral_indicator (hC n).compl]
  refine hPre.congr fun n ↦ ?_
  rw [integral_withDensity_eq_integral_toReal_smul (hw n).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hW₀ n _),smul_eq_mul,H]

end NHBandPoisson
