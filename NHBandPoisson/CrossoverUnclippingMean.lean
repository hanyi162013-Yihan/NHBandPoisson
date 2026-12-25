module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute mean convergence and bounded fourth moments permit
unclipping an insertion in the presence of a square-integrable weight. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem eventually_integrable_sq_and_tendsto_integral_sq_of_fourth_bound
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (f : ∀ n,Ω n→ℝ) (hf : ∀ n,Measurable (f n))
    (hf₀ : ∀ n z,0≤f n z) {A : ℝ} (hA : 0≤A)
    (hI : ∀ᶠ n in atTop,Integrable (f n) (μ n) ∧
      Integrable (fun z ↦ (f n z)^4) (μ n) ∧ (∫ z,(f n z)^4 ∂μ n)≤A)
    (hL : Tendsto (fun n ↦ ∫ z,f n z ∂μ n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop,Integrable (fun z ↦ (f n z)^2) (μ n)) ∧
    Tendsto (fun n ↦ ∫ z,(f n z)^2 ∂μ n) atTop (𝓝 0) := by
  have hPoint (b : ℝ) (hb : 0<b) (n : ℕ) (z : Ω n) :
      (f n z)^2≤b*f n z+(b^2)⁻¹*(f n z)^4 := by
    let y := f n z
    have hy : 0≤y := hf₀ n z
    change y^2≤b*y+(b^2)⁻¹*y^4
    rcases le_total y b with h|h
    · calc
        _ ≤ b*y := by rw [sq]; exact mul_le_mul_of_nonneg_right h hy
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · refine (show y^2≤(b^2)⁻¹*y^4 from ?_).trans (le_add_of_nonneg_left (by positivity))
      rw [← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hb)]
      calc
        _ ≤ y^2*y^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h 2) (sq_nonneg _)
        _ = _ := by ring
  have hInt (b : ℝ) (hb : 0<b) : ∀ᶠ n in atTop,
      Integrable (fun z ↦ (f n z)^2) (μ n) ∧
      (∫ z,(f n z)^2 ∂μ n)≤b*(∫ z,f n z ∂μ n)+(b^2)⁻¹*A := by
    filter_upwards [hI] with n hn
    have hB := (hn.1.const_mul b).add (hn.2.1.const_mul ((b^2)⁻¹))
    have h₂ : Integrable (fun z ↦ (f n z)^2) (μ n) :=
      hB.mono' ((hf n).pow_const 2).aestronglyMeasurable
        (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint b hb n z)
    refine ⟨h₂,(integral_mono h₂ hB (hPoint b hb n)).trans ?_⟩
    change (∫ z,b*f n z+(b^2)⁻¹*(f n z)^4 ∂μ n)≤_
    rw [integral_add (hn.1.const_mul b) (hn.2.1.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn.2.2 (by positivity))
  refine ⟨(hInt 1 zero_lt_one).mono (fun _ h ↦ h.1),?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := 1+2*(A+1)/ε
  have hb : 0<b := by unfold b; positivity
  have hb₁ : 1≤b := by unfold b; exact le_add_of_nonneg_right (by positivity)
  have hsmall : (b^2)⁻¹*A<ε/2 := by
    rw [← div_eq_inv_mul,div_lt_iff₀ (sq_pos_of_pos hb)]
    have h₁ : A<ε/2*b := by
      unfold b
      field_simp [hε.ne']
      nlinarith only [hε]
    exact h₁.trans_le (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact le_mul_of_one_le_right hb.le hb₁) (half_pos hε).le)
  have hLim : Tendsto (fun n ↦ b*∫ z,f n z ∂μ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hL.const_mul b
  filter_upwards [hInt b hb,hLim.eventually_le_const (half_pos hε)] with n hn hLimn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hn.2.trans_lt ((add_lt_add_of_le_of_lt hLimn hsmall).trans_eq (add_halves _))

theorem tendsto_integral_mul_of_integral_sq_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (f g : ∀ n,Ω n→ℝ)
    (hf : ∀ n,Measurable (f n)) (hg : ∀ n,Measurable (g n))
    (hf₀ : ∀ n z,0≤f n z) (hg₀ : ∀ n z,0≤g n z)
    {K : ℝ}
    (hF : ∀ᶠ n in atTop,Integrable (fun z ↦ (f n z)^2) (μ n))
    (hG : ∀ᶠ n in atTop,Integrable (fun z ↦ (g n z)^2) (μ n) ∧ (∫ z,(g n z)^2 ∂μ n)≤K)
    (hLim : Tendsto (fun n ↦ ∫ z,(f n z)^2 ∂μ n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop,Integrable (fun z ↦ f n z*g n z) (μ n)) ∧
      Tendsto (fun n ↦ ∫ z,f n z*g n z ∂μ n) atTop (𝓝 0) := by
  have hLp : ∀ᶠ n in atTop,MemLp (f n) 2 (μ n) ∧ MemLp (g n) 2 (μ n) ∧
      (∫ z,(g n z)^2 ∂μ n)≤K := by
    filter_upwards [hF,hG] with n hn hm
    exact ⟨(memLp_two_iff_integrable_sq (hf n).aestronglyMeasurable).mpr hn,
      (memLp_two_iff_integrable_sq (hg n).aestronglyMeasurable).mpr hm.1,hm.2⟩
  refine ⟨hLp.mono (fun _ hn ↦ hn.1.integrable_mul hn.2.1),?_⟩
  have hh := (Real.continuous_sqrt.continuousAt.tendsto.comp hLim).mul_const (Real.sqrt K)
  simp only [Real.sqrt_zero,zero_mul] at hh
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun z ↦ mul_nonneg (hf₀ n z) (hg₀ n z))
    ?_ hh
  filter_upwards [hLp] with n hn
  have h := integral_mul_norm_le_sqrt_integral_sq hn.1 hn.2.1
  simp only [Real.norm_of_nonneg (hf₀ n _),Real.norm_of_nonneg (hg₀ n _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn.2.2) (Real.sqrt_nonneg _))

end NHBandPoisson
