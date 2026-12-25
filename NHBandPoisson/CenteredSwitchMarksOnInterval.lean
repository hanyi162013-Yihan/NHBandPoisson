module

public import NHBandPoisson.CenteredLineSwitchMarks

/-! Centered switch marks on a finite interval are determined by any
subconfiguration that contains every nearest label on the interval. -/

@[expose] public section

noncomputable section

open Function Filter Metric Set
open scoped Topology

namespace NHBandPoisson

theorem centeredLineSwitchMarks_inter_time_Ioo_translate {I : Type*} (x : I → ℂ) (a r : ℝ) :
    translateCenteredSwitchMark a '' (centeredLineSwitchMarks x ∩ Prod.fst ⁻¹' Ioo a (a+r)) =
      centeredLineSwitchMarks (fun j ↦ x j-(a:ℂ)) ∩ Prod.fst ⁻¹' Ioo 0 r := by
  rw [centeredLineSwitchMarks_translate,← image_inter_preimage]
  congr 1
  have he : (translateCenteredSwitchMark a) ⁻¹' (Prod.fst ⁻¹' Ioo 0 r) =
      Prod.fst ⁻¹' Ioo a (a+r) := by
    ext p
    change (0 < p.1-a ∧ p.1-a < r) ↔ (a < p.1 ∧ p.1 < a+r)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he]

theorem centeredLineSwitchMarks_inter_eq_of_far_outside {I J : Type*} (x : I → ℂ)
    (f : J → I) (j₀ : J) (a r : ℝ)
    (hFar : ∀ i ∉ range f, ∀ t ∈ Icc 0 r,
      dist (x (f j₀)-(a:ℂ)) (t:ℂ) < dist (x i-(a:ℂ)) (t:ℂ)) :
    centeredLineSwitchMarks x ∩ Prod.fst ⁻¹' Ioo a (a+r) =
      centeredLineSwitchMarks (x ∘ f) ∩ Prod.fst ⁻¹' Ioo a (a+r) := by
  apply (injective_translateCenteredSwitchMark a).image_injective
  rw [centeredLineSwitchMarks_inter_time_Ioo_translate,centeredLineSwitchMarks_inter_time_Ioo_translate,
    centeredLineSwitchMarks_inter_time_Ioo,centeredLineSwitchMarks_inter_time_Ioo]
  let y (i : I) := x i-(a:ℂ)
  change centeredSegmentSwitchMark '' directedSegmentSwitchMarks y y r =
    centeredSegmentSwitchMark '' directedSegmentSwitchMarks (y ∘ f) (y ∘ f) r
  rw [directedSegmentSwitchMarks_eq_of_far_outside y y f j₀ r hFar]

end NHBandPoisson
