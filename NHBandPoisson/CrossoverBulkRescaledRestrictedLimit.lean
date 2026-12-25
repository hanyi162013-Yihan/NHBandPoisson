module

public import NHBandPoisson.CrossoverBulkSourceRescaleBound
public import NHBandPoisson.CrossoverSchurWeightedSmallEvents

/-! The ambient-width source and restriction to a set of asymptotically
full measure preserve the orbital integral limit under fourth moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 4900000 in
theorem eventually_integrable_and_tendsto_bulkSourceRescale_restrict_of_moments
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    (D : ∀ n,Set (Ω n)) (hD : ∀ n,MeasurableSet (D n))
    (hSmall : Tendsto (fun n ↦ (μ n) (D n)ᶜ) atTop (𝓝 0))
    {s : ℕ→ℝ} (hs : Tendsto s atTop (𝓝 0)) (Z F : ∀ n,Ω n→ℂ)
    (hZ : ∀ n,Measurable (Z n)) (hF : ∀ n,Measurable (F n))
    {M A B : ℝ≥0∞} (hM : M≠⊤) (hA : A≠⊤) (hB : B≠⊤)
    (hMom : ∀ᶠ n in atTop,(μ n) univ≤M ∧
      (∫⁻ x,ENNReal.ofReal (Real.exp (12*‖Z n x‖)) ∂μ n)≤A ∧
      (∫⁻ x,‖F n x‖ₑ^4 ∂μ n)≤B)
    {c : ℂ} (hLim : Tendsto (fun n ↦ ∫ x,Complex.exp (Z n x)*F n x ∂μ n) atTop (𝓝 c)) :
    let G n (x : Ω n) := Complex.exp ((1+(s n:ℂ))*Z n x)*F n x
    (∀ᶠ n in atTop,Integrable (G n) ((μ n).restrict (D n))) ∧
      Tendsto (fun n ↦ ∫ x in D n,G n x ∂μ n) atTop (𝓝 c) := by
  intro G
  let w n (x : Ω n) := Real.exp (3*‖Z n x‖)
  let U n (x : Ω n) := w n x*‖F n x‖
  let g n (x : Ω n) := Complex.exp (Z n x)*F n x
  let C := (A^(1/2:ℝ)*B^(1/2:ℝ))^(1/2:ℝ)
  have hC : C≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB))
  have hw n : Measurable (w n) := ((hZ n).norm.const_mul 3).exp
  have hU n : Measurable (U n) := (hw n).mul (hF n).norm
  have hg n : Measurable (g n) := (Complex.continuous_exp.measurable.comp (hZ n)).mul (hF n)
  have hG n : Measurable (G n) :=
    (Complex.continuous_exp.measurable.comp ((hZ n).const_mul _)).mul (hF n)
  have hW n x : 0≤w n x := Real.exp_nonneg _
  have hUn n x : 0≤U n x := mul_nonneg (hW n x) (norm_nonneg _)
  have hEN n x : ENNReal.ofReal (U n x)=ENNReal.ofReal (w n x)*‖F n x‖ₑ := by
    unfold U
    rw [ENNReal.ofReal_mul (hW n x),ofReal_norm]
  have hDom n x : ‖g n x‖≤U n x := by
    unfold g U w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr (by linarith [norm_nonneg (Z n x)]))) (norm_nonneg _)
  have hDom' n (hn : |s n|≤1) x : ‖G n x‖≤U n x := by
    unfold G U w
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    have h := norm_add_le (1:ℂ) (s n:ℂ)
    rw [norm_one,Complex.norm_real,Real.norm_eq_abs] at h
    exact (mul_le_mul_of_nonneg_right (h.trans (add_le_add_right hn 1)) (norm_nonneg _)).trans
      (by linarith [norm_nonneg (Z n x)])
  have hMom' : ∀ᶠ n in atTop,∀ E : Set (Ω n),
      (∫⁻ x in E,ENNReal.ofReal (U n x) ∂μ n)≤C*((μ n) E)^(1/2:ℝ) := by
    filter_upwards [hMom] with n hn
    intro E
    have h₄ : (∫⁻ x,(ENNReal.ofReal (w n x))^4 ∂μ n)≤A := by
      refine (lintegral_congr (fun x ↦ ?_)).trans_le hn.2.1
      rw [← ENNReal.ofReal_pow (hW n x)]
      unfold w
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    simp_rw [hEN]
    exact setLIntegral_mul_le_of_fourth_bounds (μ n) E (hw n).ennreal_ofReal (hF n).enorm h₄ hn.2.2
  let H := C*M^(1/2:ℝ)
  have hH : H≠⊤ := ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM)
  have hUI : ∀ᶠ n in atTop, Integrable (U n) (μ n) ∧ (∫ x,U n x ∂μ n)≤H.toReal := by
    filter_upwards [hMom,hMom'] with n h₀ h₁
    have hBound : (∫⁻ x,ENNReal.ofReal (U n x) ∂μ n)≤H := by
      have h := (h₁ univ).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h₀.1 (by norm_num)))
      simpa only [Measure.restrict_univ,H] using h
    have hI : Integrable (U n) (μ n) := ⟨(hU n).aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).mpr (by
        simpa only [Real.norm_of_nonneg (hUn n _)] using hBound.trans_lt hH.lt_top)⟩
    refine ⟨hI,?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (hUn n)) (hU n).aestronglyMeasurable]
    exact ENNReal.toReal_mono hH hBound
  have hs₀ : Tendsto (fun n ↦ |s n|) atTop (𝓝 0) := by simpa using hs.abs
  have hs₁ := hs₀.eventually_le_const (by norm_num : (0:ℝ)<1)
  have hGI : ∀ᶠ n in atTop,Integrable (G n) (μ n) ∧ Integrable (g n) (μ n) := by
    filter_upwards [hUI,hs₁] with n hn hsn
    exact ⟨hn.1.mono' (hG n).aestronglyMeasurable (.of_forall (hDom' n hsn)),
      hn.1.mono' (hg n).aestronglyMeasurable (.of_forall (hDom n))⟩
  have hPerturb := tendsto_integral_bulkSourceRescale_error μ hs Z F hUI
  have hFull : Tendsto (fun n ↦ ∫ x,G n x ∂μ n) atTop (𝓝 c) := by
    have h := hLim.add hPerturb
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hGI] with n hn
    change (∫ x,g n x ∂μ n)+(∫ x,(Complex.exp ((1+(s n:ℂ))*Z n x)-Complex.exp (Z n x))*F n x
      ∂μ n)=_
    simp_rw [sub_mul]
    rw [integral_sub hn.1 hn.2,add_sub_cancel]
  let E n := C*((μ n) (D n)ᶜ)^(1/2:ℝ)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (hSmall.ennrpow_const (1/2:ℝ)) (Or.inr hC)
    simpa only [E,ENNReal.zero_rpow_of_pos (by norm_num : 0<(1/2:ℝ)),mul_zero] using h
  have hOut : Tendsto (fun n ↦ ∫ x in (D n)ᶜ,G n x ∂μ n) atTop (𝓝 0) := by
    have hReal : Tendsto (fun n ↦ (E n).toReal) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero,Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hE
    refine squeeze_zero_norm' ?_ hReal
    filter_upwards [hMom',hs₁,hE.eventually_lt_const ENNReal.zero_lt_top] with n hn hsn hf
    have h := (enorm_integral_le_lintegral_enorm (μ:=(μ n).restrict (D n)ᶜ) (G n)).trans
      ((lintegral_mono fun x ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hDom' n hsn x)).trans (hn _))
    simpa only [toReal_enorm] using ENNReal.toReal_mono hf.ne h
  refine ⟨hGI.mono (fun n hn ↦ hn.1.restrict),?_⟩
  have h := hFull.sub hOut
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hGI] with n hn
  change (∫ x,G n x ∂μ n)-(∫ x in (D n)ᶜ,G n x ∂μ n)=_
  rw [← integral_add_compl (hD n) hn.1,add_sub_cancel_right]

end NHBandPoisson
