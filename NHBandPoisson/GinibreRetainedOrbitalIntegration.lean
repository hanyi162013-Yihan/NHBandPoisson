module

public import NHBandPoisson.GinibreSignedChartAbsoluteMoment
public import NHBandPoisson.GinibreMicroscopicSourceOrbitalAverage

/-! Uniform absolute control of the retained fibers justifies the
Haar integration of the signed orbital estimate. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5300000 in
theorem integrable_and_enorm_integral_ginibreOrbitalFibers_sub_le
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (H : Measure A) (ν : Measure X) [IsProbabilityMeasure H] [SFinite ν]
    (f : A×X→ℂ) (hf : Measurable f)
    (w : A→ℂ) (hw : Measurable w) (hwI : Integrable w H) (c P : ℂ)
    {B L D : ℝ≥0∞} (hB : B≠⊤) (hL : L≠⊤)
    (hwB : ∀ u,‖w u‖ₑ≤B)
    (hAbs : ∀ u,(∫⁻ x,‖f (u,x)‖ₑ ∂ν)≤L)
    (hErr : ∀ u,‖(∫ x,f (u,x) ∂ν)/P-c‖ₑ≤D) :
    Integrable (fun p : A×X ↦ w p.1*f p) (H.prod ν) ∧
    ‖(∫ p : A×X,w p.1*f p ∂H.prod ν)/P-(∫ u,w u ∂H)*c‖ₑ≤B*D := by
  let F (p : A×X) := w p.1*f p
  have hF : Measurable F := (hw.comp measurable_fst).mul hf
  have hBF : (∫⁻ p,‖F p‖ₑ ∂H.prod ν)≤B*L := by
    rw [lintegral_prod _ hF.enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : A,B*L ∂H := by
        apply lintegral_mono
        intro u
        have h : (∫⁻ x,‖F (u,x)‖ₑ ∂ν)=‖w u‖ₑ*(∫⁻ x,‖f (u,x)‖ₑ ∂ν) := by
          simp only [F,enorm_mul]
          exact lintegral_const_mul' _ _ enorm_ne_top
        change (∫⁻ x,‖F (u,x)‖ₑ ∂ν)≤B*L
        rw [h]
        exact mul_le_mul' (hwB u) (hAbs u)
      _ = _ := by simp
  have hI : Integrable F (H.prod ν) := ⟨hF.aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr (hBF.trans_lt (ENNReal.mul_ne_top hB hL).lt_top)⟩
  refine ⟨hI,?_⟩
  let g (u : A) := w u*((∫ x,f (u,x) ∂ν)/P)
  let b (u : A) := w u*c
  have hgInt (u : A) : g u=(∫ x,F (u,x) ∂ν)/P := by
    change w u*((∫ x,f (u,x) ∂ν)/P)=(∫ x,w u*f (u,x) ∂ν)/P
    rw [integral_const_mul,mul_div_assoc]
  have hg : Integrable g H := (hI.integral_prod_left.div_const P).congr
    (ae_of_all _ fun u ↦ (hgInt u).symm)
  have hb : Integrable b H := hwI.mul_const _
  have hEq : (∫ p : A×X,F p ∂H.prod ν)/P-(∫ u,w u ∂H)*c=∫ u,g u-b u ∂H := by
    rw [integral_sub hg hb,integral_prod F hI,← integral_div]
    have h₁ : (∫ u,g u ∂H)=∫ u,(∫ x,F (u,x) ∂ν)/P ∂H :=
      integral_congr_ae (ae_of_all _ hgInt)
    have h₂ : (∫ u,b u ∂H)=(∫ u,w u ∂H)*c := integral_mul_const _ _
    rw [h₁,h₂]
  rw [hEq]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ _ : A,B*D ∂H := by
      apply lintegral_mono
      intro u
      change ‖w u*((∫ x,f (u,x) ∂ν)/P)-w u*c‖ₑ≤_
      rw [← mul_sub,enorm_mul]
      exact mul_le_mul' (hwB u) (hErr u)
    _ = _ := by simp

end NHBandPoisson
