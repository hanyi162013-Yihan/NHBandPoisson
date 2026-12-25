module

public import NHBandPoisson.GinibreClosedAngularHeatLikelihoodMeasure

/-! Angular transport commutes with the independent positive-frame
and radial variables. The resulting formula applies to signed tests. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem integral_ginibre_retainedAngular_of_measureTransport
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ν : Measure S) (μ η : Measure Ω) [SFinite μ] [SFinite η]
    (w : Ω→ℝ) (hw : Measurable w) (hw₀ : ∀ y,0≤w y)
    {d : ℝ≥0∞} (T : Ω→Ω) (hT : Measurable T)
    (hTransport : μ.withDensity (fun y ↦ ENNReal.ofReal (w y))=d • η.map T)
    (F : S×Ω→ℂ) (hF : Measurable F) :
    (∫ x : S×Ω,w x.2 • F x ∂ν.prod μ)=
      d.toReal • ∫ x : S×Ω,F (x.1,T x.2) ∂ν.prod η := by
  let a (x : S×Ω) := ENNReal.ofReal (w x.2)
  have ha : Measurable a := (hw.comp measurable_snd).ennreal_ofReal
  have ha₁ : ∀ᵐ x ∂ν.prod μ,a x<⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hProd : (ν.prod μ).withDensity a=d • (ν.prod η).map (Prod.map id T) := by
    rw [← prod_withDensity_right hw.ennreal_ofReal,hTransport,Measure.prod_smul_right]
    congr 1
    rw [← Measure.map_prod_map ν η measurable_id hT,Measure.map_id]
  have hRead : Measurable (Prod.map id T : S×Ω→S×Ω) :=
    measurable_fst.prodMk (hT.comp measurable_snd)
  calc
    _ = ∫ x : S×Ω,F x ∂(ν.prod μ).withDensity a := by
      rw [integral_withDensity_eq_integral_toReal_smul ha ha₁]
      simp only [a,ENNReal.toReal_ofReal (hw₀ _)]
    _ = _ := by
      rw [hProd,integral_smul_measure,integral_map hRead.aemeasurable hF.aestronglyMeasurable]
      rfl

end NHBandPoisson
