module

public import NHBandPoisson.MatchingFibreObservationLaw
public import Mathlib.MeasureTheory.Measure.Real

/-! Coincidence of fibre laws outside an exceptional event gives
an event-wise variation bound by the probability of that event. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem abs_measureReal_prod_map_sub_le_of_matching_fibre_laws_off {A B C X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (κ : Measure C) [IsProbabilityMeasure κ]
    {R : A → X} {F : A × B → Y} {G : A × C → Y}
    (hR : Measurable R) (hF : Measurable F) (hG : Measurable G)
    {E : Set A} (hE : MeasurableSet E)
    (hLaw : ∀ᵐ a ∂μ, a ∉ E → ν.map (fun b ↦ F (a, b)) = κ.map (fun c ↦ G (a, c)))
    (D : Set (X × Y)) :
    |((μ.prod ν).map (fun p ↦ (R p.1, F p))).real D -
      ((μ.prod κ).map (fun p ↦ (R p.1, G p))).real D| ≤ μ.real E := by
  let T (p : A × B) := (R p.1, F p)
  let U (p : A × C) := (R p.1, G p)
  have hT : Measurable T := (hR.comp measurable_fst).prodMk hF
  have hU : Measurable U := (hR.comp measurable_fst).prodMk hG
  let μ₀ := μ.restrict Eᶜ
  let μ₁ := μ.restrict E
  have hμ : μ₀ + μ₁ = μ := Measure.restrict_compl_add_restrict hE
  let P₀ := (μ₀.prod ν).map T
  let Q₀ := (μ₀.prod κ).map U
  let P₁ := (μ₁.prod ν).map T
  let Q₁ := (μ₁.prod κ).map U
  have hMatch : P₀ = Q₀ :=
    map_prod_of_matching_fibre_laws μ₀ ν κ hR hF hG ((ae_restrict_iff' hE.compl).mpr hLaw)
  have hP : (μ.prod ν).map T = P₀ + P₁ := by
    rw [← hμ, Measure.add_prod, Measure.map_add _ _ hT]
  have hQ : (μ.prod κ).map U = Q₀ + Q₁ := by
    rw [← hμ, Measure.add_prod, Measure.map_add _ _ hU]
  have hP₁ : P₁.real univ = μ.real E := by
    change ((μ₁.prod ν).map T univ).toReal = μ.real E
    rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
      show ν univ = 1 from measure_univ, mul_one, Measure.restrict_apply_univ]
    rfl
  have hQ₁ : Q₁.real univ = μ.real E := by
    change ((μ₁.prod κ).map U univ).toReal = μ.real E
    rw [Measure.map_apply hU MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
      show κ univ = 1 from measure_univ, mul_one, Measure.restrict_apply_univ]
    rfl
  have hPBound := (measureReal_mono (μ := P₁) (subset_univ D)).trans_eq hP₁
  have hQBound := (measureReal_mono (μ := Q₁) (subset_univ D)).trans_eq hQ₁
  change |((μ.prod ν).map T).real D - ((μ.prod κ).map U).real D| ≤ _
  rw [hP, hQ, measureReal_add_apply, measureReal_add_apply, hMatch, add_sub_add_left_eq_sub]
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ measureReal_nonneg |>.trans hPBound,
    sub_le_self _ measureReal_nonneg |>.trans hQBound⟩

end NHBandPoisson
