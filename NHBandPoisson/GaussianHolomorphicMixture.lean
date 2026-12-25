module

public import NHBandPoisson.GaussianHolomorphicDisk
public import Mathlib.MeasureTheory.Measure.Prod

/-! Tonelli's theorem transfers the local estimates to positive mixtures
of Gaussian-weighted holomorphic functions. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def gaussianHolomorphicMixture (μ : Measure Ω) (b : Ω → ℝ≥0∞)
    (a : Ω → ℝ) (f : Ω → ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ p, b p*ENNReal.ofReal (gaussianHolomorphicWeight (a p) (f p) z) ∂μ

theorem measurable_gaussianHolomorphicWeight_joint
    {a : Ω → ℝ} {f : Ω → ℂ → ℂ} (ha : Measurable a)
    (hf : Measurable (fun p : Ω × ℂ ↦ f p.1 p.2)) :
    Measurable (fun p : Ω × ℂ ↦ gaussianHolomorphicWeight (a p.1) (f p.1) p.2) := by
  unfold gaussianHolomorphicWeight
  exact (((ha.comp measurable_fst).neg.mul (measurable_snd.norm.pow_const (2:ℕ))).exp.mul
    (hf.norm.pow_const (2:ℕ)))

theorem measurable_gaussianHolomorphicMixture (μ : Measure Ω) [SFinite μ]
    {b : Ω → ℝ≥0∞} {a : Ω → ℝ} {f : Ω → ℂ → ℂ}
    (hb : Measurable b) (ha : Measurable a) (hf : Measurable (fun p : Ω × ℂ ↦ f p.1 p.2)) :
    Measurable (gaussianHolomorphicMixture μ b a f) := by
  let G (p : Ω × ℂ) := b p.1*ENNReal.ofReal (gaussianHolomorphicWeight (a p.1) (f p.1) p.2)
  have hG : Measurable G := (hb.comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp (measurable_gaussianHolomorphicWeight_joint ha hf))
  exact (hG.comp measurable_swap).lintegral_prod_right'

private theorem ofReal_le_add_ennreal {u v k t : ℝ} (u' : ℝ≥0∞) (hv : 0≤v)
    (hk : 0≤k) (ht : 0≤t) (h : u≤v+k*t) :
    u'*ENNReal.ofReal u≤u'*ENNReal.ofReal v+ENNReal.ofReal k*(u'*ENNReal.ofReal t) := by
  calc
    _ ≤ u'*ENNReal.ofReal (v+k*t) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h)
    _ = _ := by
      rw [ENNReal.ofReal_add hv (mul_nonneg hk ht),ENNReal.ofReal_mul hk,mul_add]
      ac_rfl

set_option maxHeartbeats 750000 in
theorem gaussianHolomorphicMixture_variation_of_diskIntegral
    (μ : Measure Ω) [SFinite μ] (b : Ω → ℝ≥0∞) (a : Ω → ℝ) (f : Ω → ℂ → ℂ)
    (hb : Measurable b) (ha : Measurable a) (hf : Measurable (fun p : Ω × ℂ ↦ f p.1 p.2))
    (hEntire : ∀ p, Differentiable ℂ (f p)) (hA : ∀ p, 0≤a p) {R : ℝ} (hR : 0<R)
    (hScale : ∀ p, a p*R^2≤24) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D := gaussianHolomorphicMixture μ b a f
    let M := ∫⁻ w in ball (0:ℂ) R, D w
    let C := gaussianHolomorphicDiskScale R
    let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*M
    D 0≤ENNReal.ofReal C*M ∧ D ζ≤D 0+E ∧ D 0≤D ζ+E := by
  let G (p : Ω) (w : ℂ) := gaussianHolomorphicWeight (a p) (f p) w
  let D := gaussianHolomorphicMixture μ b a f
  let C := gaussianHolomorphicDiskScale R
  let k := 124*(‖ζ‖/R)*C
  let ν := (volume : Measure ℂ).restrict (ball (0:ℂ) R)
  let V (p : Ω) := ∫⁻ w, ENNReal.ofReal (G p w) ∂ν
  let U (p : Ω) := ∫ w, G p w ∂ν
  let M := ∫⁻ w, D w ∂ν
  have hC : 0≤C := gaussianHolomorphicDiskScale_nonneg R
  have hk : 0≤k := by unfold k; positivity
  have hG : Measurable (fun p : Ω × ℂ ↦ ENNReal.ofReal (G p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussianHolomorphicWeight_joint ha hf)
  have hV : Measurable V := hG.lintegral_prod_right'
  have hBV : Measurable (fun p ↦ b p*V p) := hb.mul hV
  have hU (p : Ω) : 0≤U p := integral_nonneg (gaussianHolomorphicWeight_nonneg _ _)
  have hUV (p : Ω) : ENNReal.ofReal (U p)=V p := by
    apply ofReal_integral_eq_lintegral_ofReal
    · exact ((continuous_gaussianHolomorphicWeight _ (hEntire p).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    · exact ae_of_all _ (gaussianHolomorphicWeight_nonneg _ _)
  have hMeas (w : ℂ) : Measurable (fun p ↦ b p*ENNReal.ofReal (G p w)) :=
    hb.mul (hG.comp (measurable_id.prodMk measurable_const))
  have hMass : (∫⁻ p, b p*V p ∂μ)=M := by
    have hB : Measurable (fun p : Ω × ℂ ↦ b p.1*ENNReal.ofReal (G p.1 p.2)) :=
      (hb.comp measurable_fst).mul hG
    have hEq (p : Ω) : b p*V p=∫⁻ w, b p*ENNReal.ofReal (G p w) ∂ν :=
      (lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))).symm
    simp_rw [hEq]
    exact lintegral_lintegral_swap hB.aemeasurable
  have hBounds (p : Ω) :
      G p 0≤C*U p ∧ |G p ζ-G p 0|≤k*U p := by
    have h := gaussianHolomorphic_variation_le_diskIntegral (hEntire p) (hA p) hR (hScale p) hζ
    simpa only [G,C,U,ν,k,mul_assoc] using h
  have hCenter : D 0≤ENNReal.ofReal C*M := by
    change (∫⁻ p, b p*ENNReal.ofReal (G p 0) ∂μ)≤_
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal C*(b p*V p) ∂μ := by
        apply lintegral_mono
        intro p
        have hp := ENNReal.ofReal_le_ofReal (hBounds p).1
        rw [ENNReal.ofReal_mul hC,hUV p] at hp
        exact (mul_le_mul' le_rfl hp).trans_eq (by ac_rfl)
      _ = _ := by rw [lintegral_const_mul _ hBV,hMass]
  have hBoth (v w : ℂ) (hv : ∀ p, G p w≤G p v+k*U p) : D w≤D v+ENNReal.ofReal k*M := by
    change (∫⁻ p, b p*ENNReal.ofReal (G p w) ∂μ)≤_
    calc
      _ ≤ ∫⁻ p, b p*ENNReal.ofReal (G p v)+ENNReal.ofReal k*(b p*V p) ∂μ := by
        apply lintegral_mono
        intro p
        simpa only [← hUV p] using (ofReal_le_add_ennreal (b p)
          (gaussianHolomorphicWeight_nonneg _ _ _) hk (hU p) (hv p))
      _ = _ := by
        rw [lintegral_add_left (hMeas v),lintegral_const_mul _ hBV,hMass]
        rfl
  refine ⟨hCenter,hBoth 0 ζ (fun p ↦ ?_),hBoth ζ 0 (fun p ↦ ?_)⟩
  · linarith only [(le_abs_self (G p ζ-G p 0)).trans (hBounds p).2]
  · have h := (le_abs_self (G p 0-G p ζ))
    rw [abs_sub_comm] at h
    linarith only [h.trans (hBounds p).2]

end NHBandPoisson
