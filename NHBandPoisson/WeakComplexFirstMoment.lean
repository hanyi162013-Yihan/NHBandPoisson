module

public import NHBandPoisson.WeakMeasureUniformMoment
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A uniform second moment passes the complex first moment
through weak probability convergence. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem integrable_and_tendsto_integral_id_complex_of_weak_square_bound
    {P : ℕ → ProbabilityMeasure ℂ} {Q : ProbabilityMeasure ℂ}
    (hLaw : Tendsto P atTop (𝓝 Q)) {B : ℝ}
    (hB : ∀ᶠ n in atTop, Integrable (fun z : ℂ ↦ ‖z‖^2) (P n : Measure ℂ) ∧
      (∫ z : ℂ, ‖z‖^2 ∂(P n : Measure ℂ))≤B) :
    Integrable (id : ℂ → ℂ) (Q : Measure ℂ) ∧
      Tendsto (fun n ↦ ∫ z : ℂ, z ∂(P n : Measure ℂ)) atTop (𝓝 (∫ z : ℂ, z ∂(Q : Measure ℂ))) := by
  let g (z : ℂ) := ‖z‖^2
  have hg : Continuous g := continuous_norm.pow 2
  have hg₀ (z : ℂ) : 0≤g z := sq_nonneg _
  have hL := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ:=(Q : Measure ℂ)) (μs:=fun n ↦ (P n : Measure ℂ)) hg hg₀
    (fun S hS ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLaw hS)
  have hB' : ∀ᶠ n in atTop, (∫⁻ z, ENNReal.ofReal (g z) ∂(P n : Measure ℂ))≤ENNReal.ofReal B := by
    filter_upwards [hB] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (ae_of_all _ hg₀)]
    exact ENNReal.ofReal_le_ofReal hn.2
  have hL' : (∫⁻ z, ENNReal.ofReal (g z) ∂(Q : Measure ℂ))≤ENNReal.ofReal B :=
    hL.trans (liminf_le_of_le (by isBoundedDefault) fun c hc ↦
      let ⟨_,h₁,h₂⟩ := (hc.and hB').exists
      h₁.trans h₂)
  have hgI : Integrable g (Q : Measure ℂ) :=
    ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hg₀)).mpr
      (hL'.trans_lt ENNReal.ofReal_lt_top)⟩
  have h1 (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : Integrable g μ) :
      Integrable (id : ℂ → ℂ) μ :=
    (hμ.add (integrable_const 1)).mono' continuous_id.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by change ‖z‖≤‖z‖^2+1; nlinarith only [sq_nonneg (‖z‖-1)])
  have hQ := h1 (Q : Measure ℂ) hgI
  have hP : ∀ᶠ n in atTop, Integrable (id : ℂ → ℂ) (P n : Measure ℂ) :=
    hB.mono fun n hn ↦ h1 (P n : Measure ℂ) hn.1
  have hConv₀ {f : ℂ → ℝ} (hFc : Continuous f) (hF₀ : ∀ z, 0≤f z) (hDom : ∀ z, f z≤‖z‖) :
      Tendsto (fun n ↦ ∫ z, f z ∂(P n : Measure ℂ)) atTop (𝓝 (∫ z, f z ∂(Q : Measure ℂ))) := by
    have hF (μ : Measure ℂ) (hI : Integrable (id : ℂ → ℂ) μ) : Integrable f μ :=
      hI.norm.mono' hFc.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hF₀ z)]; exact hDom z)
    refine tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound
      hLaw hFc hF₀ (hF _ hQ) (hP.mono fun n h ↦ hF _ h) (B:=B) ?_
    filter_upwards [hB] with n hn
    have hG : Integrable (fun z ↦ (f z)^2) (P n : Measure ℂ) :=
      hn.1.mono' (hFc.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hF₀ z) (hDom z) 2)
    exact ⟨hG,(integral_mono hG hn.1 fun z ↦ pow_le_pow_left₀ (hF₀ z) (hDom z) 2).trans hn.2⟩
  have hConv {f : ℂ → ℝ} (hFc : Continuous f) (hDom : ∀ z, |f z|≤‖z‖) :
      Tendsto (fun n ↦ ∫ z, f z ∂(P n : Measure ℂ)) atTop (𝓝 (∫ z, f z ∂(Q : Measure ℂ))) := by
    let fPos (z : ℂ) := max 0 (f z)
    let fNeg (z : ℂ) := max 0 (-f z)
    have hPosC : Continuous fPos := continuous_const.max hFc
    have hNegC : Continuous fNeg := continuous_const.max hFc.neg
    have hPos (z : ℂ) : fPos z≤‖z‖ := max_le (norm_nonneg _) ((le_abs_self _).trans (hDom z))
    have hNeg (z : ℂ) : fNeg z≤‖z‖ := max_le (norm_nonneg _) ((neg_le_abs _).trans (hDom z))
    have h := (hConv₀ hPosC (fun _ ↦ le_max_left _ _) hPos).sub (hConv₀ hNegC (fun _ ↦ le_max_left _ _) hNeg)
    have he (μ : Measure ℂ) (hI : Integrable (id : ℂ → ℂ) μ) :
        (∫ z, fPos z ∂μ)-(∫ z, fNeg z ∂μ)=∫ z, f z ∂μ := by
      have hU : Integrable fPos μ := hI.norm.mono' hPosC.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (le_max_left 0 (f z))]; exact hPos z)
      have hV : Integrable fNeg μ := hI.norm.mono' hNegC.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (le_max_left 0 (-f z))]; exact hNeg z)
      rw [← integral_sub hU hV]
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by
        rcases le_total 0 (f z) with h | h
        · simp [fPos,fNeg,max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
        · simp [fPos,fNeg,max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
    rw [he _ hQ] at h
    exact h.congr' (hP.mono fun n hn ↦ he _ hn)
  have hr := hConv Complex.continuous_re Complex.abs_re_le_norm
  have hi := hConv Complex.continuous_im Complex.abs_im_le_norm
  have h := ((Complex.continuous_ofReal.tendsto _).comp hr).add
    (((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I)
  have he (μ : Measure ℂ) (hI : Integrable (id : ℂ → ℂ) μ) :
      (((∫ z, z.re ∂μ):ℝ):ℂ)+(((∫ z, z.im ∂μ):ℝ):ℂ)*Complex.I=∫ z, z ∂μ := by
    have hI' : Integrable (fun z : ℂ ↦ z) μ := hI
    have hr : (∫ z : ℂ, z.re ∂μ)=(∫ z : ℂ, z ∂μ).re := integral_re hI'
    have hi : (∫ z : ℂ, z.im ∂μ)=(∫ z : ℂ, z ∂μ).im := integral_im hI'
    rw [hr,hi]
    exact Complex.re_add_im _
  rw [he _ hQ] at h
  exact ⟨hQ,h.congr' (hP.mono fun n hn ↦ he _ hn)⟩

end NHBandPoisson
