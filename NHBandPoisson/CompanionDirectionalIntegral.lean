module

public import NHBandPoisson.CompanionSegmentBound
public import NHBandPoisson.CompanionPoleIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Average the segment estimate over its starting point and then over
directions. A finite set of poles and critical points can be avoided
for almost every starting point in each fixed direction. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem ae_segment_avoids_finite (s : Set ℂ) (hs : s.Finite) {h : ℂ} (hh : h≠0) :
    ∀ᵐ x : ℂ ∂volume, ∀ t : ℝ, x+(t:ℂ)*h∉s := by
  have h₁ (a : ℂ) : ∀ᵐ x : ℂ ∂volume, ∀ t : ℝ, x+(t:ℂ)*h≠a := by
    let V := Submodule.span ℝ ({h}:Set ℂ)
    have hV : V≠⊤ := by
      intro hv
      have hDim := finrank_span_singleton (K := ℝ) hh
      change Module.finrank ℝ V=1 at hDim
      rw [hv,finrank_top,Complex.finrank_real_complex] at hDim
      omega
    have hNull : volume (V:Set ℂ)=0 := Measure.addHaar_submodule volume V hV
    have hAE : ∀ᵐ z : ℂ ∂volume, z∉(V:Set ℂ) := by
      rw [ae_iff]
      push Not
      exact hNull
    have ht := (measurePreserving_add_right (volume : Measure ℂ) (-a)).quasiMeasurePreserving.ae hAE
    filter_upwards [ht] with x hx t he
    apply hx
    have hEq : x+(-a)=(-t:ℝ) • h := by
      rw [← he,neg_smul,Complex.real_smul]
      abel
    rw [hEq]
    exact V.smul_mem (-t) (Submodule.subset_span (mem_singleton h))
  filter_upwards [hs.eventually_all.mpr (fun a _ ↦ h₁ a)] with x hx t ht
  exact hx (x+(t:ℂ)*h) ht t rfl

private theorem lintegral_ball_translate_le {F : ℂ → ℝ≥0∞} (hF : Measurable F)
    {c h : ℂ} {R T : ℝ} (hRT : R+‖h‖≤T) :
    (∫⁻ x in ball c R, F (x+h))≤∫⁻ x in ball c T, F x := by
  let G := (ball c T).indicator F
  have hG : Measurable G := hF.indicator measurableSet_ball
  have hDom {x : ℂ} (hx : x∈ball c R) : x+h∈ball c T := by
    rw [mem_ball,dist_eq_norm] at hx ⊢
    have he : x+h-c=(x-c)+h := by abel
    rw [he]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hx le_rfl).trans_le hRT)
  calc
    _ = ∫⁻ x in ball c R, G (x+h) := by
      refine setLIntegral_congr_fun measurableSet_ball (fun x hx ↦ ?_)
      exact (indicator_of_mem (hDom hx) _).symm
    _ ≤ ∫⁻ x : ℂ, G (x+h) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ x : ℂ, G x := (measurePreserving_add_right (volume : Measure ℂ) h).lintegral_comp hG
    _ = _ := lintegral_indicator measurableSet_ball F

noncomputable def logarithmicDerivativeSize (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖deriv (deriv f) z‖/‖deriv f z‖)

theorem measurable_logarithmicDerivativeSize (f : ℂ → ℂ) :
    Measurable (logarithmicDerivativeSize f) := by
  unfold logarithmicDerivativeSize
  have hd : Measurable (deriv f) := measurable_deriv f
  have hd₂ : Measurable (deriv (deriv f)) := measurable_deriv (deriv f)
  exact ENNReal.measurable_ofReal.comp (hd₂.norm.div hd.norm)

theorem measurable_companionLogPositive {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal
      (Real.log ‖normalizedMeromorphicCompanion f p.1 (p.1+p.2)‖)) := by
  let F (p : ℂ × ℂ) := (f (p.1+p.2)-f p.1)/(p.2*deriv f p.1)
  let G (p : ℂ × ℂ) := normalizedMeromorphicCompanion f p.1 (p.1+p.2)
  have hd : Measurable (fun p : ℂ × ℂ ↦ deriv f p.1) := by
    change Measurable (deriv f ∘ Prod.fst)
    exact (measurable_deriv f).comp measurable_fst
  have hF : Measurable F :=
    ((hf.comp (measurable_fst.add measurable_snd)).sub (hf.comp measurable_fst)).div
      (measurable_snd.mul hd)
  have he (p : ℂ × ℂ) : G p = if p.2=0 then deriv f p.1/deriv f p.1 else F p := by
    by_cases hp : p.2=0
    · simp [G,hp,normalizedMeromorphicCompanion,dslope_same]
    · have hn : p.1+p.2≠p.1 := fun e ↦ hp (add_left_cancel (by simpa only [add_zero] using e : p.1+p.2=p.1+0))
      rw [if_neg hp]
      unfold G F
      rw [normalizedMeromorphicCompanion_of_ne hn,add_sub_cancel_left]
  have hG : Measurable G := by
    rw [show G = (fun p : ℂ × ℂ ↦ if p.2=0 then deriv f p.1/deriv f p.1 else F p) from funext he]
    exact (hd.div hd).ite (measurable_snd (measurableSet_singleton 0)) hF
  exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp hG.norm)

set_option maxHeartbeats 1450000 in
/-- The disk integral of the positive logarithm of the companion
quotient is controlled by the derivative variation on the enlarged disk. -/
theorem lintegral_companionLogPositive_le {f : ℂ → ℂ}
    (s : Set ℂ) (hs : s.Finite) {c h : ℂ} {R T : ℝ} (hh : h≠0)
    (hRT : R+‖h‖≤T)
    (hGood : ∀ z∈ball c T, z∉s → AnalyticAt ℂ f z ∧ deriv f z≠0) :
    (∫⁻ x in ball c R, ENNReal.ofReal (Real.log ‖normalizedMeromorphicCompanion f x (x+h)‖))≤
      ENNReal.ofReal ‖h‖ * ∫⁻ z in ball c T, logarithmicDerivativeSize f z := by
  let μ := (volume : Measure ℂ).restrict (ball c R)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let D := logarithmicDerivativeSize f
  let γ (p : ℂ × ℝ) := p.1+(p.2:ℂ)*h
  let H (x : ℂ) := ∫⁻ t, D (γ (x,t)) ∂ν
  have hγ : Measurable γ := (show Continuous γ by unfold γ; fun_prop).measurable
  have hD : Measurable D := measurable_logarithmicDerivativeSize f
  have hDH : Measurable (fun p ↦ D (γ p)) := hD.comp hγ
  have hH : Measurable H := hDH.lintegral_prod_right
  have hPoint : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.log ‖normalizedMeromorphicCompanion f x (x+h)‖)≤
      ENNReal.ofReal ‖h‖*H x := by
    filter_upwards [ae_restrict_of_ae (ae_segment_avoids_finite s hs hh),ae_restrict_mem measurableSet_ball]
      with x hx hxR
    have hPath (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : γ (x,t)∈ball c T := by
      have hxR' : ‖x-c‖<R := by simpa only [mem_ball,dist_eq_norm] using hxR
      have hHt : ‖(t:ℂ)*h‖≤‖h‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have he : γ (x,t)-c=(x-c)+(t:ℂ)*h := by unfold γ; abel
      rw [mem_ball,dist_eq_norm,he]
      exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hxR' hHt).trans_le hRT)
    have hA (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := hGood (γ (x,t)) (hPath t ht) (hx t)
    have hSeg := log_norm_normalizedMeromorphicCompanion_le_segment hh
      (fun t ht ↦ (hA t ht).1) (fun t ht ↦ (hA t ht).2)
    let B (t : ℝ) := ‖deriv (deriv f) (γ (x,t))‖/‖deriv f (γ (x,t))‖
    have hBi : Integrable B ν := by
      have hG₁ : ContinuousOn (fun t ↦ deriv f (γ (x,t))) (Icc (0:ℝ) 1) := by
        intro t ht
        have he : ContinuousAt (deriv f) (γ (x,t)) := (hA t ht).1.deriv.continuousAt
        have hLine : Continuous (fun u : ℝ ↦ γ (x,u)) := by dsimp [γ]; fun_prop
        have hComp := ContinuousAt.comp_of_eq he (hLine.continuousAt (x := t))
          (show (fun u : ℝ ↦ γ (x,u)) t = γ (x,t) by rfl)
        exact hComp.continuousWithinAt
      have hG₂ : ContinuousOn (fun t ↦ deriv (deriv f) (γ (x,t))) (Icc (0:ℝ) 1) := by
        intro t ht
        have he : ContinuousAt (deriv (deriv f)) (γ (x,t)) := (hA t ht).1.deriv.deriv.continuousAt
        have hLine : Continuous (fun u : ℝ ↦ γ (x,u)) := by dsimp [γ]; fun_prop
        have hComp := ContinuousAt.comp_of_eq he (hLine.continuousAt (x := t))
          (show (fun u : ℝ ↦ γ (x,u)) t = γ (x,t) by rfl)
        exact hComp.continuousWithinAt
      have hCont : ContinuousOn B (Icc (0:ℝ) 1) :=
        hG₂.norm.div hG₁.norm (fun t ht ↦ norm_ne_zero_iff.mpr (hA t ht).2)
      exact (hCont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    change ENNReal.ofReal (Real.log ‖normalizedMeromorphicCompanion f x (x+h)‖)≤ENNReal.ofReal ‖h‖*H x
    have he : H x = ENNReal.ofReal (∫ t in (0:ℝ)..1, B t) := by
      rw [intervalIntegral.integral_of_le zero_le_one,ofReal_integral_eq_lintegral_ofReal hBi
        (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))]
      rfl
    rw [he,← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hSeg
  change (∫⁻ x, _ ∂μ)≤_
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ‖h‖*H x ∂μ := lintegral_mono_ae hPoint
    _ = ENNReal.ofReal ‖h‖*(∫⁻ t, ∫⁻ x, D (γ (x,t)) ∂μ ∂ν) := by
      rw [lintegral_const_mul _ hH]
      change _ = _
      exact congrArg _ (lintegral_lintegral_swap hDH.aemeasurable)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      have hAE : ∀ᵐ t ∂ν, (∫⁻ x, D (γ (x,t)) ∂μ)≤∫⁻ z in ball c T, D z := by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
        change (∫⁻ x in ball c R, D (x+(t:ℂ)*h))≤_
        apply lintegral_ball_translate_le hD
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
        exact (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)).trans hRT
      refine (lintegral_mono_ae hAE).trans_eq ?_
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,mul_one]

end NHBandPoisson
