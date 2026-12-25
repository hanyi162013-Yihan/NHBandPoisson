module

public import Mathlib.MeasureTheory.Measure.Prod

/-! Measurable observations with the same conditional distribution on
each fibre induce the same joint law with the base observation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem map_prod_of_matching_fibre_laws {A B C X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B) [IsFiniteMeasure ν]
    (κ : Measure C) [IsFiniteMeasure κ]
    {R : A → X} {F : A × B → Y} {G : A × C → Y}
    (hR : Measurable R) (hF : Measurable F) (hG : Measurable G)
    (hLaw : ∀ᵐ a ∂μ, ν.map (fun b ↦ F (a, b)) = κ.map (fun c ↦ G (a, c))) :
    (μ.prod ν).map (fun p ↦ (R p.1, F p)) = (μ.prod κ).map (fun p ↦ (R p.1, G p)) := by
  let T (p : A × B) := (R p.1, F p)
  let U (p : A × C) := (R p.1, G p)
  have hT : Measurable T := (hR.comp measurable_fst).prodMk hF
  have hU : Measurable U := (hR.comp measurable_fst).prodMk hG
  let _ : IsFiniteMeasure ((μ.prod ν).map T) := Measure.isFiniteMeasure_map _ _
  apply Measure.ext_prod
  intro S D hS hD
  change (μ.prod ν).map T (S ×ˢ D) = (μ.prod κ).map U (S ×ˢ D)
  rw [Measure.map_apply hT (hS.prod hD), Measure.map_apply hU (hS.prod hD),
    Measure.prod_apply (hT (hS.prod hD)), Measure.prod_apply (hU (hS.prod hD))]
  apply lintegral_congr_ae
  filter_upwards [hLaw] with a ha
  by_cases h : R a ∈ S
  · have hT' : Prod.mk a ⁻¹' (T ⁻¹' (S ×ˢ D)) = (fun b : B ↦ F (a, b)) ⁻¹' D := by
      ext b
      simp [T, h]
    have hU' : Prod.mk a ⁻¹' (U ⁻¹' (S ×ˢ D)) = (fun c : C ↦ G (a, c)) ⁻¹' D := by
      ext c
      simp [U, h]
    have hFB : Measurable (fun b : B ↦ F (a, b)) := hF.comp measurable_prodMk_left
    have hGC : Measurable (fun c : C ↦ G (a, c)) := hG.comp measurable_prodMk_left
    rw [hT', hU', ← Measure.map_apply hFB hD, ← Measure.map_apply hGC hD, ha]
  · have hT' : Prod.mk a ⁻¹' (T ⁻¹' (S ×ˢ D)) = ∅ := by
      ext b
      simp [T, h]
    have hU' : Prod.mk a ⁻¹' (U ⁻¹' (S ×ˢ D)) = ∅ := by
      ext c
      simp [U, h]
    rw [hT', hU', measure_empty, measure_empty]

end NHBandPoisson
