module

public import NHBandPoisson.GinibreRetainedCutoffHaar
public import NHBandPoisson.GinibreRetainedAngularCutoffFactor

/-! The Haar height integral inherits an absolute bound proved on
closed angular increments, uniformly in the initial Haar height. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "U" => Fin (l+1)→G

set_option maxHeartbeats 6600000 in
theorem integrable_and_lintegral_enorm_ginibreMarkedHaarAngular_le
    {X : Type*} [MeasurableSpace X] (η : Measure X) [SFinite η]
    (W : ℝ) (n : ℕ) (q : ℝ) (χ : G×U→ℝ) (hχ : Measurable χ)
    (A : U→ℂ) (hA : Measurable A) (f : X×U→ℂ) (hf : Measurable f)
    (hClose : ∀ a y,ginibreOrderedFinProduct y=1 →
      A y=(χ (a,y):ℂ)*ginibreRingOrdinaryAngularFactor W n q (ginibreClosedHeightReadout a y))
    {D : ℝ≥0∞} (hD : D≠⊤) :
    let H := complexUnitaryHaar (Fin k)
    let μ := (Measure.pi (fun _ : Fin l ↦ H)).map ginibreClosedIncrements
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ H)
    let c (u : U) := χ (u 0,ginibreCyclicHeightIncrements u)
    let F (x : X×U) := (c x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n q x.2*f x
    (∀ a : G,(∫⁻ p : X×U,‖A p.2*f (p.1,ginibreClosedHeightReadout a p.2)‖ₑ ∂η.prod μ)≤D) →
    Integrable F (η.prod ν) ∧ (∫⁻ x,‖F x‖ₑ ∂η.prod ν)≤D := by
  intro H μ ν c F hSlices
  let T (p : G×(X×U)) := (p.2.1,ginibreClosedHeightReadout p.1 p.2.2)
  let J (p : G×(X×U)) := A p.2.2*f (T p)
  have hT : MeasurePreserving T (H.prod (η.prod μ)) (η.prod ν) :=
    measurePreserving_ginibreClosedHeightReadout_prod_reorder H l η
  have hJ : Measurable J := (hA.comp measurable_snd.snd).mul (hf.comp hT.measurable)
  have hc : Measurable c := hχ.comp ((measurable_pi_apply 0).prodMk measurable_ginibreCyclicHeightIncrements)
  have hF : Measurable F := ((Complex.measurable_ofReal.comp (hc.comp measurable_snd)).mul
    ((measurable_ginibreRingOrdinaryAngularFactor W n q).comp measurable_snd)).mul hf
  have hProd : Measurable (@ginibreOrderedFinProduct G _ (l+1)) := measurable_ginibreOrderedFinProduct (l+1)
  have hm : Measurable (@ginibreClosedIncrements G _ l) := measurable_ginibreClosedIncrements l
  have hμ : ∀ᵐ y ∂μ,ginibreOrderedFinProduct y=1 :=
    (ae_map_iff hm.aemeasurable (measurableSet_eq_fun hProd measurable_const)).2
      (ae_of_all _ ginibreOrderedFinProduct_closedIncrements)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hμ₁ : ∀ᵐ p : X×U ∂η.prod μ,ginibreOrderedFinProduct p.2=1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hProd.comp measurable_snd) measurable_const)).2
      (ae_of_all _ fun _ ↦ hμ)
  have hμ₂ : ∀ᵐ p : G×(X×U) ∂H.prod (η.prod μ),ginibreOrderedFinProduct p.2.2=1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hProd.comp measurable_snd.snd) measurable_const)).2
      (ae_of_all _ fun _ ↦ hμ₁)
  have hEq : F∘T=ᵐ[H.prod (η.prod μ)] J := by
    filter_upwards [hμ₂] with p hp
    have hY : c (ginibreClosedHeightReadout p.1 p.2.2)=χ (p.1,p.2.2) := by
      simp only [c,ginibreClosedHeightReadout_zero,ginibreCyclicHeightIncrements_readout _ _ hp]
    change (c (ginibreClosedHeightReadout p.1 p.2.2):ℂ)*_ *f (T p)=A p.2.2*f (T p)
    rw [hY,← hClose p.1 p.2.2 hp]
  have hL : (∫⁻ p,‖F p‖ₑ ∂η.prod ν)≤D := by
    rw [← hT.lintegral_comp hF.enorm]
    calc
      _ = ∫⁻ p,‖J p‖ₑ ∂H.prod (η.prod μ) :=
        lintegral_congr_ae (hEq.mono fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖ₑ) h)
      _ = ∫⁻ a,∫⁻ p,‖J (a,p)‖ₑ ∂η.prod μ ∂H := lintegral_prod _ hJ.enorm.aemeasurable
      _ ≤ ∫⁻ _ : G,D ∂H := lintegral_mono hSlices
      _ = D := by simp
  exact ⟨⟨hF.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr
    (hL.trans_lt (lt_top_iff_ne_top.mpr hD))⟩,hL⟩

end NHBandPoisson
