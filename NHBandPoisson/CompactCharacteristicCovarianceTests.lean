module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Compact

/-! A characteristic covariance defines a uniformly bounded linear
functional on the continuous tests of a compact observation. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {X G : Type*} [MeasurableSpace X] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G]

private theorem integrable_compactCharacteristicTest (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X→G} (hg : Measurable g) (f : C(G,ℂ)) :
    Integrable (fun x ↦ f (g x)) μ :=
  (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hg).aestronglyMeasurable
    (ae_of_all _ fun x ↦ f.norm_coe_le_norm (g x))

private theorem integrable_compactCharacteristicTest_mul (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X→G} (hg : Measurable g) {s : X→ℂ} (hs : Measurable s)
    (hS : ∀ x,‖s x‖≤1) (f : C(G,ℂ)) :
    Integrable (fun x ↦ s x*f (g x)) μ :=
  (integrable_compactCharacteristicTest μ hg f).bdd_mul (c:=1) hs.aestronglyMeasurable (ae_of_all _ hS)

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem norm_compactCharacteristicCovarianceTest_le (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X→G) (s : X→ℂ) (hS : ∀ x,‖s x‖≤1) (f : C(G,ℂ)) :
    ‖(∫ x,s x*f (g x) ∂μ)-(∫ x,s x ∂μ)*(∫ x,f (g x) ∂μ)‖≤2*‖f‖ := by
  have h₁ : ‖∫ x,s x*f (g x) ∂μ‖≤‖f‖ := by
    have H (x : X) : ‖s x*f (g x)‖≤‖f‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hS x)).trans (f.norm_coe_le_norm _)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ H)
  have h₂ : ‖∫ x,s x ∂μ‖≤1 := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ hS)
  have h₃ : ‖∫ x,f (g x) ∂μ‖≤‖f‖ := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ)
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm (g x))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,two_mul]
  exact add_le_add h₁ ((mul_le_of_le_one_left (norm_nonneg _) h₂).trans h₃)

set_option maxHeartbeats 8500000 in
def compactCharacteristicCovarianceCLM (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X→G} (hg : Measurable g) {s : X→ℂ} (hs : Measurable s)
    (hS : ∀ x,‖s x‖≤1) : C(G,ℂ) →L[ℂ] ℂ :=
  let F (f : C(G,ℂ)) := (∫ x,s x*f (g x) ∂μ)-(∫ x,s x ∂μ)*(∫ x,f (g x) ∂μ)
  let L : C(G,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := F
      map_add' := fun f h ↦ by
        simp only [F,ContinuousMap.add_apply,mul_add]
        rw [integral_add (integrable_compactCharacteristicTest_mul μ hg hs hS f)
          (integrable_compactCharacteristicTest_mul μ hg hs hS h),
          integral_add (integrable_compactCharacteristicTest μ hg f) (integrable_compactCharacteristicTest μ hg h)]
        ring
      map_smul' := fun c f ↦ by
        simp only [F,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
        have h : (fun x ↦ s x*(c*f (g x))) = fun x ↦ c*(s x*f (g x)) := by
          funext x
          ring
        rw [h,integral_const_mul,integral_const_mul]
        ring }
  L.mkContinuous 2 (norm_compactCharacteristicCovarianceTest_le μ g s hS)

theorem compactCharacteristicCovarianceCLM_apply (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X→G} (hg : Measurable g) {s : X→ℂ} (hs : Measurable s) (hS : ∀ x,‖s x‖≤1)
    (f : C(G,ℂ)) :
    compactCharacteristicCovarianceCLM μ hg hs hS f =
      (∫ x,s x*f (g x) ∂μ)-(∫ x,s x ∂μ)*(∫ x,f (g x) ∂μ) := rfl

theorem norm_compactCharacteristicCovarianceCLM_le (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X→G} (hg : Measurable g) {s : X→ℂ} (hs : Measurable s) (hS : ∀ x,‖s x‖≤1) :
    ‖compactCharacteristicCovarianceCLM μ hg hs hS‖≤2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (norm_compactCharacteristicCovarianceTest_le μ g s hS)

theorem norm_compactCharacteristicCovarianceCLM_sub_le_integral
    (μ : Measure X) [IsProbabilityMeasure μ] {U V : X→G}
    (hU : Measurable U) (hV : Measurable V) {s : X→ℂ} (hs : Measurable s)
    (hS : ∀ x,‖s x‖≤1) (f : C(G,ℂ)) :
    ‖compactCharacteristicCovarianceCLM μ hU hs hS f-
      compactCharacteristicCovarianceCLM μ hV hs hS f‖≤
      2*(∫ x,‖f (U x)-f (V x)‖ ∂μ) := by
  let D (x : X) := f (U x)-f (V x)
  let J := ∫ x,s x ∂μ
  have hD : Integrable D μ := (integrable_compactCharacteristicTest μ hU f).sub
    (integrable_compactCharacteristicTest μ hV f)
  have hJ : ‖J‖≤1 := by
    simpa only [J,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ hS)
  have hL : ‖∫ x,s x*D x ∂μ‖≤∫ x,‖D x‖ ∂μ := by
    refine norm_integral_le_of_norm_le hD.norm (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hS x)
  have hR : ‖J*(∫ x,D x ∂μ)‖≤∫ x,‖D x‖ ∂μ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hJ).trans (norm_integral_le_integral_norm _)
  have hCov : compactCharacteristicCovarianceCLM μ hU hs hS f-
      compactCharacteristicCovarianceCLM μ hV hs hS f =
      (∫ x,s x*D x ∂μ)-J*(∫ x,D x ∂μ) := by
    dsimp only [D,J,compactCharacteristicCovarianceCLM_apply]
    simp only [mul_sub]
    rw [integral_sub (integrable_compactCharacteristicTest_mul μ hU hs hS f)
      (integrable_compactCharacteristicTest_mul μ hV hs hS f),
      integral_sub (integrable_compactCharacteristicTest μ hU f) (integrable_compactCharacteristicTest μ hV f)]
    ring
  rw [hCov,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hL hR)

theorem norm_compactCharacteristicCovarianceCLM_mark_sub_le_integral
    (μ : Measure X) [IsProbabilityMeasure μ] {U : X→G}
    (hU : Measurable U) {s z : X→ℂ} (hs : Measurable s) (hz : Measurable z)
    (hS : ∀ x,‖s x‖≤1) (hZ : ∀ x,‖z x‖≤1) (f : C(G,ℂ)) :
    ‖compactCharacteristicCovarianceCLM μ hU hs hS f-
      compactCharacteristicCovarianceCLM μ hU hz hZ f‖≤
      2*‖f‖*(∫ x,‖s x-z x‖ ∂μ) := by
  let D (x : X) := s x-z x
  let J := ∫ x,f (U x) ∂μ
  have hsI : Integrable s μ := (integrable_const (1:ℝ)).mono' hs.aestronglyMeasurable (ae_of_all _ hS)
  have hzI : Integrable z μ := (integrable_const (1:ℝ)).mono' hz.aestronglyMeasurable (ae_of_all _ hZ)
  have hD : Integrable D μ := hsI.sub hzI
  have hJ : ‖J‖≤‖f‖ := by
    simpa only [J,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ)
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm (U x))
  have hL : ‖∫ x,D x*f (U x) ∂μ‖≤‖f‖*(∫ x,‖D x‖ ∂μ) := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hD.norm.const_mul _)
    exact ae_of_all _ fun x ↦ by
      change ‖D x*f (U x)‖≤‖f‖*‖D x‖
      rw [norm_mul,mul_comm ‖f‖]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  have hR : ‖(∫ x,D x ∂μ)*J‖≤‖f‖*(∫ x,‖D x‖ ∂μ) := by
    rw [norm_mul,mul_comm ‖f‖]
    exact mul_le_mul (norm_integral_le_integral_norm _) hJ (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hCov : compactCharacteristicCovarianceCLM μ hU hs hS f-
      compactCharacteristicCovarianceCLM μ hU hz hZ f =
      (∫ x,D x*f (U x) ∂μ)-(∫ x,D x ∂μ)*J := by
    dsimp only [D,J,compactCharacteristicCovarianceCLM_apply]
    simp only [sub_mul]
    rw [integral_sub (integrable_compactCharacteristicTest_mul μ hU hs hS f)
      (integrable_compactCharacteristicTest_mul μ hU hz hZ f),integral_sub hsI hzI]
    ring
  rw [hCov]
  exact ((norm_sub_le _ _).trans (add_le_add hL hR)).trans_eq (by ring)

theorem tendsto_continuousLinearMap_apply_zero_of_dense_span {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} (hS : Dense (Submodule.span ℂ S : Set E))
    (F : ℕ→E→L[ℂ] ℂ) (C : ℝ) (hC : ∀ n,‖F n‖≤C)
    (h : ∀ f∈S,Tendsto (fun n ↦ F n f) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
  have h₀ : 0≤C := (norm_nonneg _).trans (hC 0)
  have hSpan : ∀ y∈Submodule.span ℂ S,Tendsto (fun n ↦ F n y) atTop (𝓝 0) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simpa only [map_zero] using tendsto_const_nhds
    | add a b ha hb hA hB => simpa only [map_add,zero_add] using hA.add hB
    | smul r a ha hA => simpa only [map_smul,smul_eq_mul,mul_zero] using hA.const_mul r
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε/(2*(C+1))
  have hr : 0<r := div_pos hε (by positivity)
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hS x) r hr
  have hyx : ‖x-y‖<r := by rwa [dist_eq_norm] at hxy
  filter_upwards [(Metric.tendsto_nhds.mp (hSpan y hy)) (ε/2) (half_pos hε)] with n hn
  rw [dist_zero_right] at hn ⊢
  have hΔ : ‖F n (x-y)‖≤C*r :=
    ((F n).le_opNorm _).trans (mul_le_mul (hC n) hyx.le (norm_nonneg _) h₀)
  have hCr : C*r≤ε/2 := by
    dsimp only [r]
    calc
      _ ≤ (C+1)*(ε/(2*(C+1))) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le
      _ = _ := by field_simp
  rw [show F n x=F n (x-y)+F n y by rw [← map_add,sub_add_cancel]]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt (hΔ.trans hCr) hn).trans_eq (add_halves ε))

end NHBandPoisson
