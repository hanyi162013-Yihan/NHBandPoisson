module

public import NHBandPoisson.PoissonSelectedLocations

/-! A state-dependent mark with a constant law on a good event
has total variation error bounded by the probability of its complement. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal

namespace NHBandPoisson

theorem abs_real_map_prod_readout_sub_prod_le_bad
    {S T K X : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace K] [MeasurableSpace X]
    (μ : Measure S) [IsFiniteMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (κ : Measure X) [IsProbabilityMeasure κ] (R : S → K) (hR : Measurable R)
    (F : S × T → X) (hF : Measurable F) {A : Set S} (hA : MeasurableSet A)
    (hLaw : ∀ᵐ s ∂μ.restrict A, ν.map (fun t ↦ F (s, t)) = κ)
    {B : Set (K × X)} (_hB : MeasurableSet B) :
    |((μ.prod ν).map (fun p ↦ (R p.1, F p))).real B - ((μ.map R).prod κ).real B| ≤ μ.real Aᶜ := by
  let μg := μ.restrict A
  let μb := μ.restrict Aᶜ
  let J (p : S × T) := (R p.1, F p)
  let E (p : S × T) := (p.1, F p)
  let H : S × X → K × X := Prod.map R id
  have hJ : Measurable J := (hR.comp measurable_fst).prodMk hF
  have hE : Measurable E := measurable_fst.prodMk hF
  have hH : Measurable H := hR.prodMap measurable_id
  have : IsFiniteMeasure μg := inferInstanceAs (IsFiniteMeasure (μ.restrict A))
  have : IsFiniteMeasure μb := inferInstanceAs (IsFiniteMeasure (μ.restrict Aᶜ))
  have hWhole : μg + μb = μ := Measure.restrict_add_restrict_compl hA
  have hGood : (μg.prod ν).map J = (μg.map R).prod κ := by
    change (μg.prod ν).map (H ∘ E) = _
    rw [← Measure.map_map hH hE, show (μg.prod ν).map E = μg.prod κ from
      map_prod_state_dependent_readout μg ν κ F hF hLaw]
    change (μg.prod κ).map (Prod.map R id) = _
    rw [← Measure.map_prod_map _ _ hR measurable_id, Measure.map_id]
  have hLeft : (μ.prod ν).map J = (μg.prod ν).map J + (μb.prod ν).map J := by
    rw [← hWhole, Measure.add_prod, Measure.map_add _ _ hJ]
  have hRight : (μ.map R).prod κ = (μg.map R).prod κ + (μb.map R).prod κ := by
    rw [← hWhole, Measure.map_add _ _ hR, Measure.add_prod]
  have hLeftBad : ((μb.prod ν).map J).real B ≤ μ.real Aᶜ := by
    refine (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq ?_
    rw [measureReal_def, Measure.map_apply hJ MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, show ν univ = 1 from measure_univ, mul_one]
    change (μ.restrict Aᶜ univ).toReal = _
    simp [measureReal_def]
  have hRightBad : ((μb.map R).prod κ).real B ≤ μ.real Aᶜ := by
    refine (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq ?_
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, show κ univ = 1 from measure_univ, mul_one,
      Measure.map_apply hR MeasurableSet.univ, preimage_univ]
    change (μ.restrict Aᶜ univ).toReal = _
    simp [measureReal_def]
  change |((μ.prod ν).map J).real B - ((μ.map R).prod κ).real B| ≤ _
  rw [hLeft, hRight, measureReal_add_apply, measureReal_add_apply, hGood]
  have hPosL : 0 ≤ ((μb.prod ν).map J).real B := measureReal_nonneg
  have hPosR : 0 ≤ ((μb.map R).prod κ).real B := measureReal_nonneg
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩


theorem map_prod_stateEndomorphism_of_invariant {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) [IsFiniteMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (F : S × T → S) (hF : Measurable F) (hInv : ∀ t, μ.map (fun s ↦ F (s, t)) = μ) :
    (μ.prod ν).map F = μ := by
  ext B hB
  rw [Measure.map_apply hF hB, Measure.prod_apply_symm (hF hB)]
  have hSection (t : T) : μ ((fun s ↦ (s, t)) ⁻¹' (F ⁻¹' B)) = μ B := by
    have hm : Measurable (fun s ↦ F (s, t)) := hF.comp (measurable_id.prodMk measurable_const)
    change μ ((fun s ↦ F (s, t)) ⁻¹' B) = _
    rw [← Measure.map_apply hm hB, hInv t]
  simp_rw [hSection, lintegral_const, measure_univ, mul_one]

end NHBandPoisson
