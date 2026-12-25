module

public import NHBandPoisson.CrossoverBulkRadialUntilt
public import NHBandPoisson.CrossoverBulkRetainedClipMeasure

/-! The shrinking determinant chart can be removed under the hard
orbital reference once its complement has vanishing tilted measure. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem measure_hard_product_le_sqrt_tilted
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (κ : Measure D)
    [IsProbabilityMeasure α] [SFinite β] [SFinite γ] [SFinite κ]
    {g : B→ℝ≥0∞} (hg : Measurable g) (h₀ : ∀ x,g x≠0) (hTop : ∀ x,g x≠⊤)
    (R : Set B) (U : Set C) {S : Set (A×(B×(C×D)))} (hS : MeasurableSet S)
    {H M K : ℝ≥0∞} (hH : (∫⁻ x,(g x)⁻¹ ∂β)≤H) (hM : γ univ≤M) (hK : κ univ≤K) :
    let P := α.prod ((β.restrict R).prod ((γ.restrict U).prod κ))
    let N := α.prod ((β.withDensity g).prod (γ.prod κ))
    P S≤(N S)^(1/2:ℝ)*(H*(M*K))^(1/2:ℝ) := by
  intro P N
  let u (p : A×(B×(C×D))) := g p.2.1
  let V := α.prod (β.prod (γ.prod κ))
  have hu : Measurable u := hg.comp (measurable_fst.comp measurable_snd)
  have hPV : P≤V := Measure.prod_mono le_rfl (Measure.prod_mono Measure.restrict_le_self
    (Measure.prod_mono Measure.restrict_le_self le_rfl))
  have hNu : V.withDensity u=N := by
    have hG : Measurable (fun p : B×(C×D) ↦ g p.1) := hg.comp measurable_fst
    unfold V N
    rw [prod_withDensity_left hg,prod_withDensity_right hG]
  have hN : (P.withDensity u) S≤N S := by
    rw [← hNu,withDensity_apply _ hS,withDensity_apply _ hS]
    exact lintegral_mono' (Measure.restrict_mono (subset_refl _) hPV) le_rfl
  have hV : (∫⁻ p,(u p)⁻¹ ∂V)≤H*(M*K) := by
    let v (p : B×(C×D)) := (g p.1)⁻¹
    have hv : Measurable v := hg.inv.comp measurable_fst
    unfold V
    rw [lintegral_prod (fun p ↦ (u p)⁻¹) hu.inv.aemeasurable]
    change (∫⁻ _ : A, (∫⁻ p,v p ∂β.prod (γ.prod κ)) ∂α)≤_
    rw [lintegral_const,measure_univ,mul_one,lintegral_prod _ hv.aemeasurable]
    have hEq (b : B) : (∫⁻ c : C×D,v (b,c) ∂γ.prod κ)=(g b)⁻¹*(γ univ*κ univ) := by
      change (∫⁻ _ : C×D,(g b)⁻¹ ∂γ.prod κ)=_
      rw [lintegral_const,← Set.univ_prod_univ,Measure.prod_prod]
    simp_rw [hEq]
    rw [lintegral_mul_const _ (show Measurable (fun b ↦ (g b)⁻¹) from hg.inv)]
    exact mul_le_mul' hH (mul_le_mul' hM hK)
  have hBound := measure_le_sqrt_tilted_measure_of_inv_moment P hu (fun p ↦ h₀ p.2.1)
    (fun p ↦ hTop p.2.1) hS
  exact hBound.trans (mul_le_mul' (ENNReal.rpow_le_rpow hN (by norm_num))
    (ENNReal.rpow_le_rpow ((lintegral_mono' hPV le_rfl).trans hV) (by norm_num)))

theorem integrable_and_enorm_setIntegral_compl_le_of_orbital_moments
    {A : Type*} [MeasurableSpace A] (μ : Measure A) {S : Set A}
    (hS : MeasurableSet S) (F : A→ℂ) (hF : Measurable F)
    {w t : A→ℝ≥0∞} (hw : Measurable w) (ht : Measurable t)
    (hDom : ∀ᵐ x ∂μ,‖F x‖ₑ≤w x*t x)
    {K H : ℝ≥0∞} (hK : K≠⊤) (hH : H≠⊤) (hμ : μ univ≠⊤)
    (hK₄ : (∫⁻ x,(w x)^4 ∂μ)≤K) (hH₄ : (∫⁻ x,(t x)^4 ∂μ)≤H) :
    Integrable F μ ∧
      ‖(∫ x,F x ∂μ)-(∫ x in S,F x ∂μ)‖ₑ≤
        (K^(1/2:ℝ)*H^(1/2:ℝ))^(1/2:ℝ)*(μ Sᶜ)^(1/2:ℝ) := by
  have hInt : Integrable F μ := by
    refine ⟨hF.aestronglyMeasurable,?_⟩
    have h₁ := setLIntegral_mul_le_of_fourth_bounds μ univ hw ht hK₄ hH₄
    rw [Measure.restrict_univ] at h₁
    exact (lintegral_mono_ae hDom).trans_lt (h₁.trans_lt (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH)))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ)).lt_top)
  refine ⟨hInt,?_⟩
  rw [← integral_add_compl hS hInt,add_sub_cancel_left]
  exact (enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_mono_ae (ae_mono Measure.restrict_le_self hDom)).trans
      (setLIntegral_mul_le_of_fourth_bounds μ Sᶜ hw ht hK₄ hH₄))

theorem eventually_integrable_and_tendsto_orbital_of_small_chart_compl
    {A : ℕ→Type*} [∀ n,MeasurableSpace (A n)] (μ : ∀ n,Measure (A n))
    (S : ∀ n,Set (A n)) (hS : ∀ n,MeasurableSet (S n))
    (F : ∀ n,A n→ℂ) (hF : ∀ n,Measurable (F n))
    (w t : ∀ n,A n→ℝ≥0∞) (hw : ∀ n,Measurable (w n)) (ht : ∀ n,Measurable (t n))
    (hDom : ∀ᶠ n in atTop,∀ᵐ x ∂μ n,‖F n x‖ₑ≤w n x*t n x)
    {K H : ℝ≥0∞} (hK : K≠⊤) (hH : H≠⊤)
    (hMom : ∀ᶠ n in atTop,μ n univ≠⊤ ∧ (∫⁻ x,(w n x)^4 ∂μ n)≤K ∧ (∫⁻ x,(t n x)^4 ∂μ n)≤H)
    (hExit : Tendsto (fun n ↦ μ n (S n)ᶜ) atTop (𝓝 0))
    {c : ℂ} (hLimit : Tendsto (fun n ↦ ∫ x in S n,F n x ∂μ n) atTop (𝓝 c)) :
    (∀ᶠ n in atTop,Integrable (F n) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x,F n x ∂μ n) atTop (𝓝 c) := by
  let J := (K^(1/2:ℝ)*H^(1/2:ℝ))^(1/2:ℝ)
  have hJ : J≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH))
  have hComp := (hMom.and hDom).mono (fun n hn ↦ integrable_and_enorm_setIntegral_compl_le_of_orbital_moments
    (μ n) (hS n) (F n) (hF n) (hw n) (ht n) hn.2 hK hH hn.1.1 hn.1.2.1 hn.1.2.2)
  refine ⟨hComp.mono (fun _ h ↦ h.1),?_⟩
  have hDst : Tendsto (fun n ↦ J*(μ n (S n)ᶜ)^(1/2:ℝ)) atTop (𝓝 0) := by
    have ht₀ := hExit.ennrpow_const (1/2:ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at ht₀
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht₀ (Or.inr hJ)
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hComp,hDst.eventually_le_const (ENNReal.ofReal_pos.mpr (half_pos he)),
    Metric.tendsto_nhds.mp hLimit _ (half_pos he)] with n hC hD hL
  have hB := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC.2.trans hD)
  rw [toReal_enorm,ENNReal.toReal_ofReal (half_pos he).le,← dist_eq_norm] at hB
  have hT := dist_triangle (∫ x,F n x ∂μ n) (∫ x in S n,F n x ∂μ n) c
  linarith

end NHBandPoisson
