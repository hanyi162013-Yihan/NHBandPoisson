module

public import NHBandPoisson.CrossoverBulkWeightedHeightTransport

/-! Signed transport with an auxiliary field. The modulus is carried by
the weighted measure and the phase stays in the observable. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "Y[" k "," l "]" => Fin (l+1)→G[k]

theorem crossoverBulkSignedWeightedHeight_prod {S : Type*} [MeasurableSpace S]
    {k l : ℕ} (κ : Measure S) [SFinite κ] (ν : Measure Y[k,l]) [SFinite ν]
    {T : Y[k,l]→Y[k,l]} (hT : Measurable T)
    {D : Y[k,l]→ℝ≥0∞} (hD : Measurable D) {c : ℝ≥0∞} (hc₀ : c≠0) (hc₁ : c≠⊤)
    (hMap : (ginibreClosedHaarIncrementMeasure k l).withDensity D=c • ν.map T)
    (B P : Y[k,l]→ℂ) (hP : Measurable P)
    (F : S×Y[k,l]→ℂ) (hF : Measurable F) :
    let H := complexUnitaryHaar (Fin k)
    let μ := Measure.pi (fun _ : Fin (l+1) ↦ H)
    let read (p : S×(G[k]×Y[k,l])) := (p.1,ginibreClosedHeightReadout p.2.1 (T p.2.2))
    let D₀ (y : Y[k,l]) := D (ginibreCyclicHeightIncrements y)
    (∀ᵐ y ∂μ,D₀ y<⊤ ∧ B y=(D₀ y).toReal • P y) →
    let g (x : S×Y[k,l]) := B x.2*F x
    let f (x : S×Y[k,l]) := P x.2*F x
    (Integrable g (κ.prod μ) ↔ Integrable (f ∘ read) (κ.prod (H.prod ν))) ∧
    (∫ x,g x ∂κ.prod μ)=c.toReal • ∫ x,f (read x) ∂κ.prod (H.prod ν) := by
  intro H μ read D₀ hBP g f
  let d (p : S×Y[k,l]) := D₀ p.2
  have hd : Measurable d := (hD.comp measurable_ginibreCyclicHeightIncrements).comp measurable_snd
  have hRead : Measurable read :=
    measurable_id.prodMap ((measurable_ginibreClosedHeightReadout l).comp (measurable_id.prodMap hT))
  have hf : Measurable f := (hP.comp measurable_snd).mul hF
  have hAll : ∀ᵐ p : S×Y[k,l] ∂κ.prod μ,d p<⊤ ∧ g p=(d p).toReal • f p := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=κ) (ν:=μ)).ae hBP] with p hp
    refine ⟨hp.1,?_⟩
    change B p.2*F p=(D₀ p.2).toReal • (P p.2*F p)
    rw [hp.2,Complex.real_smul,Complex.real_smul,mul_assoc]
  have hAe : g=ᵐ[κ.prod μ] fun p ↦ (d p).toReal • f p := hAll.mono fun _ h ↦ h.2
  have hdFin : ∀ᵐ p ∂κ.prod μ,d p<⊤ := hAll.mono fun _ h ↦ h.1
  have hMeasure : (κ.prod μ).withDensity d=c • (κ.prod (H.prod ν)).map read :=
    map_crossoverBulkWeightedHeight_prod κ ν hT hD hMap
  constructor
  · rw [integrable_congr hAe,← integrable_withDensity_iff_integrable_smul' hd hdFin,hMeasure,
      integrable_smul_measure hc₀ hc₁]
    exact integrable_map_measure hf.aestronglyMeasurable hRead.aemeasurable
  · rw [integral_congr_ae hAe,← integral_withDensity_eq_integral_toReal_smul hd hdFin,hMeasure,
      integral_smul_measure,integral_map hRead.aemeasurable hf.aestronglyMeasurable]

end NHBandPoisson
