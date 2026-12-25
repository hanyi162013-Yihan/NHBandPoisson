module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A finite product of density-weighted measures has the product density. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option backward.isDefEq.respectTransparency false in
theorem lintegral_fin_product_eq_product {n : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Fin n → Measure X} [∀ i, SigmaFinite (μ i)] {f : Fin n → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → X, ∏ i, f i (x i) ∂Measure.pi μ)=∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp [pi_empty_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0
    have he := (measurePreserving_piFinSuccAbove μ 0).symm
    have hMeas : Measurable (fun x : Fin n → X ↦ ∏ i, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    calc
      _ = ∫⁻ x : X × (Fin n → X), f 0 x.1 * ∏ i, f (Fin.succ i) (x.2 i)
          ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
        rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
        simp [Fin.prod_univ_succ,Fin.insertNthEquiv]
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by
        rw [lintegral_prod_mul (hf 0).aemeasurable hMeas.aemeasurable, ih (fun i ↦ hf i.succ)]
      _ = _ := (Fin.prod_univ_succ (fun i : Fin (n+1) ↦ ∫⁻ x, f i x ∂μ i)).symm

theorem pi_withDensity_eq_withDensity_fin {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)] (f : Fin n → X → ℝ≥0∞)
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] (hf : ∀ i, Measurable (f i)) :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi μ s,
    lintegral_fin_product_eq_product hf]
  exact Finset.prod_congr rfl fun i _ ↦ (withDensity_apply _ (hs i)).symm

theorem volume_preserving_ginibreUncurry {I J : Type*} [Fintype I] [Fintype J] :
    MeasurePreserving (MeasurableEquiv.curry I J ℝ).symm
      (volume : Measure (I → J → ℝ)) (volume : Measure (I × J → ℝ)) := by
  let e := (MeasurableEquiv.curry I J ℝ).symm
  refine ⟨e.measurable,?_⟩
  change Measure.map e (Measure.pi (fun _ : I ↦ (volume : Measure (J → ℝ)))) =
    Measure.pi (fun _ : I × J ↦ (volume : Measure ℝ))
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have he : e ⁻¹' (univ.pi s) = univ.pi (fun i ↦ univ.pi fun j ↦ s (i,j)) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · exact fun h i j ↦ h (i,j)
    · exact fun h p ↦ h p.1 p.2
  rw [he,Measure.pi_pi]
  simp only [show (volume : Measure (J → ℝ))=Measure.pi (fun _ : J ↦ (volume : Measure ℝ)) from rfl,
    Measure.pi_pi,Fintype.prod_prod_type]

end NHBandPoisson
