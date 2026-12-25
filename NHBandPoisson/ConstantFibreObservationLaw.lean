module

public import Mathlib.MeasureTheory.Measure.Prod

/-! Appending an observation with a constant conditional law produces
the product of that law and the observed first marginal. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem map_prod_of_constant_fibre_law {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B) [IsFiniteMeasure ν] (Q : Measure Y) [IsFiniteMeasure Q]
    {R : A → X} {F : A × B → Y} (hR : Measurable R) (hF : Measurable F)
    (hLaw : ∀ᵐ a ∂μ, ν.map (fun b ↦ F (a, b)) = Q) :
    (μ.prod ν).map (fun p ↦ (R p.1, F p)) = (μ.map R).prod Q := by
  let T (p : A × B) := (R p.1, F p)
  have hT : Measurable T := (hR.comp measurable_fst).prodMk hF
  let _ : IsFiniteMeasure ((μ.prod ν).map T) := Measure.isFiniteMeasure_map _ _
  apply Measure.ext_prod
  intro S U hS hU
  change (μ.prod ν).map T (S ×ˢ U) = _
  rw [Measure.map_apply hT (hS.prod hU), Measure.prod_apply (hT (hS.prod hU)),
    Measure.prod_prod, Measure.map_apply hR hS]
  have hSlice : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' (T ⁻¹' (S ×ˢ U))) =
      (R ⁻¹' S).indicator (fun _ : A ↦ Q U) a := by
    filter_upwards [hLaw] with a hA
    by_cases ha : R a ∈ S
    · have hEq : Prod.mk a ⁻¹' (T ⁻¹' (S ×ˢ U)) = (fun b : B ↦ F (a, b)) ⁻¹' U := by
        ext b
        simp [T, ha]
      have hB : Measurable (fun b : B ↦ F (a, b)) := hF.comp measurable_prodMk_left
      rw [hEq, ← Measure.map_apply hB hU, hA, indicator_of_mem (show a ∈ R ⁻¹' S from ha)]
    · have hEq : Prod.mk a ⁻¹' (T ⁻¹' (S ×ˢ U)) = ∅ := by
        ext b
        simp [T, ha]
      rw [hEq, measure_empty, indicator_of_notMem (show a ∉ R ⁻¹' S from ha)]
  rw [lintegral_congr_ae hSlice, lintegral_indicator (hR hS), lintegral_const, Measure.restrict_apply_univ]
  exact mul_comm _ _

end NHBandPoisson
