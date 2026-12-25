module

public import NHBandPoisson.GinibreFiniteProductDensity

/-! A one-site majorant can be applied to an arbitrary nonnegative
measurable joint mark before any angular or positive-frame averaging. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 4000000 in
theorem lintegral_fin_product_le_of_sitewise {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ ν : Fin n→Measure E) [∀ i,SigmaFinite (μ i)] [∀ i,SigmaFinite (ν i)]
    (C : Fin n→ℝ≥0∞) (hC : ∀ i,C i≠⊤)
    (h : ∀ (i : Fin n) (f : E→ℝ≥0∞),Measurable f → (∫⁻ x,f x ∂μ i)≤C i*(∫⁻ x,f x ∂ν i))
    (F : (Fin n→E)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x,F x ∂Measure.pi μ)≤(∏ i,C i)*(∫⁻ x,F x ∂Measure.pi ν) := by
  induction n with
  | zero => rw [show μ = ν from funext fun i ↦ i.elim0]; simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ E) 0
    let f (x : E×(Fin n→E)) := F (e.symm x)
    let μ₀ := Measure.pi (fun i : Fin n ↦ μ i.succ)
    let ν₀ := Measure.pi (fun i : Fin n ↦ ν i.succ)
    let C₀ := ∏ i : Fin n,C i.succ
    have hf : Measurable f := hF.comp e.symm.measurable
    have heμ := (measurePreserving_piFinSuccAbove μ 0).symm
    have heν := (measurePreserving_piFinSuccAbove ν 0).symm
    have hμ : (∫⁻ x,F x ∂Measure.pi μ)=∫⁻ x,f x ∂(μ 0).prod μ₀ := by
      exact (heμ.lintegral_comp_emb e.symm.measurableEmbedding F).symm
    have hν : (∫⁻ x,F x ∂Measure.pi ν)=∫⁻ x,f x ∂(ν 0).prod ν₀ := by
      exact (heν.lintegral_comp_emb e.symm.measurableEmbedding F).symm
    rw [hμ,hν,lintegral_prod _ hf.aemeasurable,lintegral_prod _ hf.aemeasurable,Fin.prod_univ_succ]
    change (∫⁻ x,∫⁻ y,f (x,y) ∂μ₀ ∂μ 0) ≤ (C 0*C₀)*(∫⁻ x,∫⁻ y,f (x,y) ∂ν₀ ∂ν 0)
    have hTail (x : E) : (∫⁻ y,f (x,y) ∂μ₀)≤C₀*(∫⁻ y,f (x,y) ∂ν₀) :=
      ih (fun i ↦ μ i.succ) (fun i ↦ ν i.succ) (fun i ↦ C i.succ)
        (fun i ↦ hC i.succ) (fun i g hg ↦ h i.succ g hg) (fun y ↦ f (x,y))
        (hf.comp (measurable_const.prodMk measurable_id))
    have hfν : Measurable (fun x : E ↦ ∫⁻ y,f (x,y) ∂ν₀) := hf.lintegral_prod_right'
    have hC₀ : C₀≠⊤ := ENNReal.prod_ne_top fun i _ ↦ hC i.succ
    refine (lintegral_mono hTail).trans ?_
    rw [lintegral_const_mul' _ _ hC₀]
    exact (mul_le_mul' le_rfl (h 0 _ hfν)).trans_eq (by ac_rfl)

end NHBandPoisson
