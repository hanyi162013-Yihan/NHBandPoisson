module

public import NHBandPoisson.CrossoverUnclippingMean
public import NHBandPoisson.CrossoverCenterFiniteSourceClip

/-! Convergence of a source to a comparator inside a clipping disk yields
square-mean convergence of the clipping error under a fourth-moment bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem integrable_and_integral_le_of_lintegral_ofReal_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X→ℝ}
    (hf : Measurable f) (h₀ : ∀ x,0≤f x) {B : ℝ≥0∞} (hB : B≠⊤)
    (h : (∫⁻ x,ENNReal.ofReal (f x) ∂μ)≤B) :
    Integrable f μ ∧ (∫ x,f x ∂μ)≤B.toReal := by
  have hI : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall h₀)).mpr (h.trans_lt hB.lt_top)⟩
  refine ⟨hI,?_⟩
  have hM := ENNReal.toReal_mono hB h
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall h₀),
    ENNReal.toReal_ofReal (integral_nonneg h₀)] at hM
  exact hM

theorem norm_sub_crossoverComplexClip_le_of_norm_le
    {r : ℝ} (hr : 0<r) {f g : ℂ} (hg : ‖g‖≤r) :
    ‖f-crossoverComplexClip r hr f‖≤‖f-g‖ := by
  rw [norm_sub_rev,norm_crossoverComplexClip_sub_self]
  exact max_le (norm_nonneg _) (by linarith only [norm_sub_norm_le f g,hg])

theorem eventually_integrable_sq_and_tendsto_integral_sq_crossoverSource_clip_error
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)]
    (μ : ∀ n,Measure (X n)) (f g : ∀ n,X n→ℂ)
    (hf : ∀ n,Measurable (f n))
    {r : ℝ} (hr : 0<r) (hG : ∀ n x,‖g n x‖≤r)
    (hI : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖f n x-g n x‖) (μ n))
    (hL : Tendsto (fun n ↦ ∫ x,‖f n x-g n x‖ ∂μ n) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B≠⊤)
    (hM : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (‖f n x‖^4) ∂μ n)≤B) :
    let e n (x : X n) := ‖f n x-crossoverComplexClip r hr (f n x)‖
    (∀ᶠ n in atTop,Integrable (fun x ↦ (e n x)^2) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x,(e n x)^2 ∂μ n) atTop (𝓝 0) := by
  intro e
  have he n : Measurable (e n) := ((hf n).sub
    ((crossoverComplexClip r hr).continuous.measurable.comp (hf n))).norm
  have h₀ n (x : X n) : 0≤e n x := norm_nonneg _
  have hPt n (x : X n) : e n x≤‖f n x-g n x‖ :=
    norm_sub_crossoverComplexClip_le_of_norm_le hr (hG n x)
  have hInt : ∀ᶠ n in atTop,Integrable (e n) (μ n) :=
    hI.mono fun n hn ↦ hn.mono' (he n).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (h₀ n x)]; exact hPt n x)
  have hLim : Tendsto (fun n ↦ ∫ x,e n x ∂μ n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg (h₀ n)) ?_ hL
    filter_upwards [hI,hInt] with n hIn hEn
    exact integral_mono hEn hIn (hPt n)
  refine eventually_integrable_sq_and_tendsto_integral_sq_of_fourth_bound μ e he h₀
    (A:=B.toReal) ENNReal.toReal_nonneg ?_ hLim
  filter_upwards [hM,hInt] with n hMn hEn
  refine ⟨hEn,integrable_and_integral_le_of_lintegral_ofReal_le ((he n).pow_const 4)
    (fun x ↦ pow_nonneg (h₀ n x) 4) hB ((lintegral_mono fun x ↦ ?_).trans hMn)⟩
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (h₀ n x) (by simpa only [sub_zero] using
    (norm_sub_crossoverComplexClip_le_of_norm_le (f:=f n x) (g:=0) hr
      (by simpa only [norm_zero] using hr.le))) 4

theorem integrable_and_integral_sq_le_of_fourth_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f g : X→ℝ) (hf : Measurable f) (hg : Measurable g)
    (h₀ : ∀ x,0≤f x) (hle : ∀ x,f x≤g x) {B : ℝ≥0∞} (hB : B≠⊤)
    (h : (∫⁻ x,ENNReal.ofReal ((g x)^4) ∂μ)≤B) :
    Integrable (fun x ↦ (f x)^2) μ ∧
      (∫ x,(f x)^2 ∂μ)≤μ.real Set.univ+B.toReal := by
  obtain ⟨hI,hVal⟩ := integrable_and_integral_le_of_lintegral_ofReal_le (μ:=μ)
    (hg.pow_const 4) (fun x ↦ pow_nonneg ((h₀ x).trans (hle x)) 4) hB h
  have hPt x : (f x)^2≤1+(g x)^4 := by
    refine (pow_le_pow_left₀ (h₀ x) (hle x) 2).trans ?_
    by_cases hx : g x≤1
    · exact (pow_le_one₀ ((h₀ x).trans (hle x)) hx).trans
        (le_add_of_nonneg_right (pow_nonneg ((h₀ x).trans (hle x)) 4))
    · have hx' : 1≤g x := le_of_not_ge hx
      exact (pow_le_pow_right₀ hx' (show 2≤(4:ℕ) by decide)).trans (le_add_of_nonneg_left zero_le_one)
  have hUpper := (integrable_const (1:ℝ)).add hI
  have hFi : Integrable (fun x ↦ (f x)^2) μ := hUpper.mono' (hf.pow_const 2).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt x)
  refine ⟨hFi,(integral_mono hFi hUpper hPt).trans ?_⟩
  change (∫ x,1+(g x)^4 ∂μ)≤_
  rw [integral_add (integrable_const (1:ℝ)) hI,integral_const,smul_eq_mul,mul_one]
  exact add_le_add le_rfl hVal

end NHBandPoisson
