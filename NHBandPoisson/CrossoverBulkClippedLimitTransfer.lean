module

public import NHBandPoisson.CrossoverBulkClipExhaustion

/-! Combining a two-parameter continuum exhaustion with uniform
finite clipping error gives convergence of the exact Schur integral. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem eventually_integrable_and_tendsto_of_independent_clip_approximations
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,Measure (X n))
    (f : ∀ n,X n→ℂ) (hf : ∀ n,Measurable (f n))
    (g : ℕ×ℕ→∀ n,X n→ℂ) (L : ℕ×ℕ→ℂ) (L₀ : ℂ)
    (hLim : Tendsto L (atTop ×ˢ atTop) (𝓝 L₀))
    (hTests : ∀ s, (∀ᶠ n in atTop,Integrable (g s n) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x,g s n x ∂μ n) atTop (𝓝 (L s)))
    (hApprox : ∀ e>0,∃ sMin : ℝ,∀ s : ℕ,(sMin≤(s:ℝ)) →
      ∃ RMin : ℝ,∀ R : ℕ,RMin≤(R:ℝ)+1 →
        ∀ᶠ n in atTop,(∫⁻ x,‖f n x-g (s,R) n x‖ₑ ∂μ n)≤ENNReal.ofReal e) :
    (∀ᶠ n in atTop,Integrable (f n) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x,f n x ∂μ n) atTop (𝓝 L₀) := by
  have hApprox' (e : ℝ) (he : 0<e) (A B : ℕ→Prop)
      (hA : ∀ᶠ s in atTop,A s) (hB : ∀ᶠ R in atTop,B R) :
      ∃ s R : ℕ,A s ∧ B R ∧
        ∀ᶠ n in atTop,(∫⁻ x,‖f n x-g (s,R) n x‖ₑ ∂μ n)≤ENNReal.ofReal e := by
    obtain ⟨sMin,h₁⟩ := hApprox e he
    obtain ⟨s,hs,hsA⟩ := ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop sMin |>.and hA).exists
    obtain ⟨RMin,h₂⟩ := h₁ s hs
    obtain ⟨R,hR,hRB⟩ := ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop RMin |>.and hB).exists
    exact ⟨s,R,hsA,hRB,h₂ R (hR.trans (le_add_of_nonneg_right zero_le_one))⟩
  constructor
  · obtain ⟨s,R,_,_,hError⟩ := hApprox' 1 zero_lt_one (fun _ ↦ True) (fun _ ↦ True)
      (.of_forall fun _ ↦ trivial) (.of_forall fun _ ↦ trivial)
    filter_upwards [(hTests (s,R)).1,hError] with n hn hEn
    exact (integrable_and_enorm_integral_sub_le_of_clipping_error (μ n) (hf n) hn ENNReal.ofReal_ne_top hEn).1
  · apply Metric.tendsto_nhds.mpr
    intro e he
    have hf₁ : ∀ᶠ s in atTop ×ˢ atTop,dist (L s) L₀<e/3 :=
      Metric.tendsto_nhds.mp hLim _ (by positivity)
    obtain ⟨A,hA,B,hB,hInside⟩ := eventually_prod_iff.mp hf₁
    obtain ⟨s,R,hs,hR,hError⟩ := hApprox' (e/3) (by positivity) A B hA hB
    have h₁ : dist (L (s,R)) L₀<e/3 := hInside hs hR
    have h₂ := Metric.tendsto_nhds.mp (hTests (s,R)).2 _ (show 0<e/3 by positivity)
    filter_upwards [(hTests (s,R)).1,h₂,hError] with n hn hDist hErr
    have H := (integrable_and_enorm_integral_sub_le_of_clipping_error (μ n) (hf n) hn ENNReal.ofReal_ne_top hErr).2
    have h₃ := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    rw [toReal_enorm,ENNReal.toReal_ofReal (by positivity : 0≤e/3),← dist_eq_norm] at h₃
    have htri₁ := dist_triangle (∫ x,f n x ∂μ n) (∫ x,g (s,R) n x ∂μ n) L₀
    have htri₂ := dist_triangle (∫ x,g (s,R) n x ∂μ n) (L (s,R)) L₀
    linarith

end NHBandPoisson
