module

public import NHBandPoisson.GinibreClosedHaarHeightReadout
public import NHBandPoisson.GinibreRetainedAngularExclusion

/-! The cutoff on the common angle and closed increments is a
measurable cutoff on the original Haar height field. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "Y" => (Fin (l+1)→G)

theorem ginibreRetainedCutoff_haar_pullback (χ : G×Y→ℝ) (hχ : Measurable χ)
    (hI : ∀ p,χ p∈Icc (0:ℝ) 1) {θ Θ : ℝ}
    (hCut : ∀ a y,ginibreOrderedFinProduct y=1 →
      ((∀ i,ginibreAngularStepEnergy (y i)<θ) → χ (a,y)=1) ∧
      (χ (a,y)≠0 → ∀ i,ginibreAngularStepEnergy (y i)<Θ)) :
    let c (u : Y) := χ (u 0,ginibreCyclicHeightIncrements u)
    Measurable c ∧ (∀ u,c u∈Icc (0:ℝ) 1) ∧
      (∀ u ∉ ginibreAngularFieldFailure θ,c u=1) ∧
      (∀ u ∈ ginibreAngularFieldFailure Θ,c u=0) ∧
      (∀ a y,ginibreOrderedFinProduct y=1 → c (ginibreClosedHeightReadout a y)=χ (a,y)) := by
  intro c
  have hc : Measurable c :=
    hχ.comp ((measurable_pi_apply 0).prodMk measurable_ginibreCyclicHeightIncrements)
  refine ⟨hc,fun _ ↦ hI _,?_,?_,?_⟩
  · intro u hu
    apply (hCut (u 0) _ (ginibreOrderedFinProduct_cyclicHeightIncrements u)).1
    intro i
    exact not_le.mp (fun hi ↦ hu ⟨i,hi⟩)
  · rintro u ⟨i,hi⟩
    by_contra h
    exact (not_lt_of_ge hi) ((hCut (u 0) _ (ginibreOrderedFinProduct_cyclicHeightIncrements u)).2 h i)
  · intro a y hy
    simp only [c,ginibreClosedHeightReadout_zero,ginibreCyclicHeightIncrements_readout a y hy]

set_option maxHeartbeats 4200000 in
theorem integrable_and_integral_ginibreRetainedCutoff_haar
    {X : Type*} [MeasurableSpace X] (η : Measure X) [SFinite η]
    (χ : G×Y→ℝ) (hχ : Measurable χ) {f : X×Y→ℂ} (hf : Measurable f) :
    let H := complexUnitaryHaar (Fin k)
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ H)
    let μ := (Measure.pi (fun _ : Fin l ↦ H)).map ginibreClosedIncrements
    let c (u : Y) := χ (u 0,ginibreCyclicHeightIncrements u)
    let F (p : G×(X×Y)) := (χ (p.1,p.2.2):ℂ)*f (p.2.1,ginibreClosedHeightReadout p.1 p.2.2)
    let F₀ (p : X×Y) := (c p.2:ℂ)*f p
    Integrable F (H.prod (η.prod μ)) →
    Integrable F₀ (η.prod ν) ∧
      (∫ p,F p ∂H.prod (η.prod μ))=(∫ p,F₀ p ∂η.prod ν) := by
  intro H ν μ c F F₀ hI
  let T (p : G×(X×Y)) := (p.2.1,ginibreClosedHeightReadout p.1 p.2.2)
  have hT : MeasurePreserving T (H.prod (η.prod μ)) (η.prod ν) :=
    measurePreserving_ginibreClosedHeightReadout_prod_reorder H l η
  have hc : Measurable c :=
    hχ.comp ((measurable_pi_apply 0).prodMk measurable_ginibreCyclicHeightIncrements)
  have hF : Measurable F₀ :=
    (Complex.measurable_ofReal.comp (hc.comp measurable_snd)).mul hf
  have hProd : Measurable (@ginibreOrderedFinProduct G _ (l+1)) :=
    measurable_ginibreOrderedFinProduct (l+1)
  have hm : Measurable (@ginibreClosedIncrements G _ l) := measurable_ginibreClosedIncrements l
  have hClose : ∀ᵐ y ∂μ,ginibreOrderedFinProduct y=1 :=
    (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun hProd measurable_const)).2
      (ae_of_all _ ginibreOrderedFinProduct_closedIncrements)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hClose' : ∀ᵐ p : X×Y ∂η.prod μ,ginibreOrderedFinProduct p.2=1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hProd.comp measurable_snd) measurable_const)).2
      (ae_of_all _ fun _ ↦ hClose)
  have hClose'' : ∀ᵐ p : G×(X×Y) ∂H.prod (η.prod μ),ginibreOrderedFinProduct p.2.2=1 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hProd.comp (measurable_snd.comp measurable_snd)) measurable_const)).2
      (ae_of_all _ fun _ ↦ hClose')
  have hEq : F=ᵐ[H.prod (η.prod μ)] F₀ ∘ T := by
    filter_upwards [hClose''] with p hp
    have hY : c (ginibreClosedHeightReadout p.1 p.2.2)=χ (p.1,p.2.2) := by
      simp only [c,ginibreClosedHeightReadout_zero,ginibreCyclicHeightIncrements_readout _ _ hp]
    change _=(c (ginibreClosedHeightReadout p.1 p.2.2):ℂ)*f (T p)
    rw [hY]
  refine ⟨(hT.integrable_comp hF.aestronglyMeasurable).mp (hI.congr hEq),?_⟩
  rw [integral_congr_ae hEq]
  rw [← hT.map_eq,integral_map hT.measurable.aemeasurable hF.aestronglyMeasurable]
  rfl

theorem enorm_integral_ginibreRetainedCutoff_haar_sub_sharp_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y₀ : Ω→Y) (hY₀ : Measurable Y₀)
    (χ : G×Y→ℝ) (hχ : Measurable χ) (hI : ∀ p,χ p∈Icc (0:ℝ) 1) {θ ε : ℝ}
    (hInner : ∀ a y,ginibreOrderedFinProduct y=1 →
      (∀ i,ginibreAngularStepEnergy (y i)<ε) → χ (a,y)=1)
    {f : Ω→ℂ} (hf : Integrable f μ) :
    let c (Y₁ : Y) := χ (Y₁ 0,ginibreCyclicHeightIncrements Y₁)
    ‖(∫ u in Y₀ ⁻¹' (ginibreAngularFieldFailure θ)ᶜ,f u ∂μ)-
      (∫ u,(c (Y₀ u):ℂ)*f u ∂μ)‖ₑ ≤
      ∫⁻ u in Y₀ ⁻¹' ginibreAngularFieldFailure (min ε θ),‖f u‖ₑ ∂μ := by
  intro c
  let x (u : Ω) := (Y₀ u 0,ginibreCyclicHeightIncrements (Y₀ u))
  have hx : Measurable x := ((measurable_pi_apply 0).comp hY₀).prodMk
    (measurable_ginibreCyclicHeightIncrements.comp hY₀)
  have hClose : ∀ᵐ u ∂μ,ginibreOrderedFinProduct (x u).2=1 :=
    ae_of_all _ fun u ↦ ginibreOrderedFinProduct_cyclicHeightIncrements (Y₀ u)
  have h := enorm_integral_ginibreRetainedAngularCutoff_sub_sharp_le μ x hx hClose χ hχ hI
    (θ:=θ) hInner f hf
  simpa only [x,c,ginibreClosedHeightReadout_cyclicHeightIncrements] using h

end NHBandPoisson
