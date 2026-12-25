module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Reordering the strict matrix entries, Haar anchor and bridge pair in
Definition 1.9. The estimate on the original product gives integrability
for the actual signed integrand in the paper's order, even if a chosen
ODE solution is only specified on the support of the path laws. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {G V X : Type*} [MeasurableSpace G] [MeasurableSpace V] [MeasurableSpace X]

private def strictFirst : V × (G × X) ≃ᵐ (G × V) × X :=
  (MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)))

theorem definition19_fubini (H : Measure G) (ν : Measure V) (μ : Measure X)
    [SFinite H] [SFinite ν] [SFinite μ] (b : ℕ)
    (f : (G × V) × X → ℂ) (g : V → G × X → ℂ)
    (hi : Integrable f ((H.prod ((ENNReal.ofReal Real.pi⁻¹)^b • ν)).prod μ))
    (he : ∀ᵐ z ∂ν.prod (H.prod μ), f ((z.2.1,z.1),z.2.2) = g z.1 z.2) :
    Integrable (fun z : V × (G × X) ↦ g z.1 z.2) (ν.prod (H.prod μ)) ∧
      (∫ z, f z ∂(H.prod ((ENNReal.ofReal Real.pi⁻¹)^b • ν)).prod μ) =
        (∫ v, ∫ y, g v y ∂H.prod μ ∂ν) / (Real.pi:ℂ)^b := by
  let c := (ENNReal.ofReal Real.pi⁻¹)^b
  have hc : c ≠ 0 := pow_ne_zero b (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  have hc' : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hp : MeasurePreserving (strictFirst (V:=V) (G:=G) (X:=X)) (ν.prod (H.prod μ))
      ((H.prod ν).prod μ) :=
    ((Measure.measurePreserving_swap (μ:=ν) (ν:=H)).prod (MeasurePreserving.id μ)).comp
      ((measurePreserving_prodAssoc ν H μ).symm MeasurableEquiv.prodAssoc)
  rw [Measure.prod_smul_right, Measure.prod_smul_left] at hi ⊢
  have h := hp.integrable_comp_of_integrable ((integrable_smul_measure hc hc').mp hi)
  have hg : Integrable (fun z : V × (G × X) ↦ g z.1 z.2) (ν.prod (H.prod μ)) := h.congr he
  refine ⟨hg,?_⟩
  have he' : (fun z : V × (G × X) ↦ f (strictFirst z)) =ᵐ[ν.prod (H.prod μ)]
      (fun z ↦ g z.1 z.2) := he
  rw [integral_smul_measure, ← hp.integral_comp' f, integral_congr_ae he',
    integral_prod _ hg, Complex.real_smul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, div_eq_inv_mul]

end NHBandPoisson
