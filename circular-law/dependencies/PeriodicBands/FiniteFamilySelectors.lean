module

public import PeriodicBands.SelectorMassParameter
public import PeriodicBands.SelectorVectorSampling

/-! # Uniform selector mass and separation for a finite prescribed law family -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

structure OriginalSelectorBox (L : RealEntryLaw) where
  ap : ℝ
  bp : ℝ
  an : ℝ
  bn : ℝ
  positive : 0 < ap
  positive_order : ap ≤ bp
  negative_order : an ≤ bn
  negative : bn < 0
  mass : ENNReal
  mass_pos : 0 < mass
  mass_le_half : mass ≤ (2 : ENNReal)⁻¹
  positive_probability : IsProbabilityMeasure L.law[|Icc ap bp]
  negative_probability : IsProbabilityMeasure L.law[|Icc an bn]
  selected_le : mass • fairComponentMixture L.law[|Icc ap bp] L.law[|Icc an bn] ≤ L.law

theorem RealEntryLaw.originalSelectorBox_nonempty (L : RealEntryLaw) : Nonempty (OriginalSelectorBox L) := by
  obtain ⟨ap, bp, an, bn, θ, ρ, hap, habp, habn, hbn, hθ, hθHalf, hPos, hNeg, hρ, hSplit⟩ :=
    L.original_selector_decomposition
  refine ⟨⟨ap, bp, an, bn, hap, habp, habn, hbn, θ, hθ, hθHalf, hPos, hNeg, ?_⟩⟩
  have hLe : θ • fairComponentMixture L.law[|Icc ap bp] L.law[|Icc an bn] ≤
      θ • fairComponentMixture L.law[|Icc ap bp] L.law[|Icc an bn] + (1 - θ) • ρ :=
    Measure.le_add_right le_rfl
  exact hLe.trans_eq hSplit.symm

theorem finite_family_common_selectors {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) :
    ∃ p : unitInterval, ∃ δ : ℝ, 0 < (p : ℝ) ∧ 0 < δ ∧
      ∃ boxes : (f : F) → OriginalSelectorBox (laws f), ∃ ρ : F → Measure ℝ,
      ∀ f, IsProbabilityMeasure (ρ f) ∧
        MeasurePreserving independentSelectorSample
          ((selectorAuxMeasure p (laws f).law[|Icc (boxes f).ap (boxes f).bp]
            (laws f).law[|Icc (boxes f).an (boxes f).bn] (ρ f)).prod
              (bernoulliMeasure true false fairChoiceParameter)) (laws f).law ∧
        δ ≤ (boxes f).ap - (boxes f).bn := by
  classical
  let boxes (f : F) : OriginalSelectorBox (laws f) := Classical.choice (laws f).originalSelectorBox_nonempty
  obtain ⟨i, hi, hMassMin⟩ := Finset.univ.exists_min_image (fun f => (boxes f).mass) Finset.univ_nonempty
  obtain ⟨j, hj, hGapMin⟩ := Finset.univ.exists_min_image
    (fun f => (boxes f).ap - (boxes f).bn) Finset.univ_nonempty
  let θ := (boxes i).mass
  have hθ : θ < 1 := (boxes i).mass_le_half.trans_lt (by norm_num)
  let p := selectorMassParameter θ hθ.le
  have hExist (f : F) : ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      MeasurePreserving independentSelectorSample
        ((selectorAuxMeasure p (laws f).law[|Icc (boxes f).ap (boxes f).bp]
          (laws f).law[|Icc (boxes f).an (boxes f).bn] ρ).prod
            (bernoulliMeasure true false fairChoiceParameter)) (laws f).law := by
    letI := (boxes f).positive_probability
    letI := (boxes f).negative_probability
    exact sample_smaller_fair_component (laws f) _ _ hθ
      (smaller_fair_component_le _ _ _ (hMassMin f (Finset.mem_univ f)) (boxes f).selected_le)
  choose ρ hρ hSample using hExist
  refine ⟨p, (boxes j).ap - (boxes j).bn,
    selectorMassParameter_pos (boxes i).mass_pos hθ.le,
    by have := (boxes j).positive; have := (boxes j).negative; linarith,
    boxes, ρ, ?_⟩
  intro f
  exact ⟨hρ f, hSample f, hGapMin f (Finset.mem_univ f)⟩

end PeriodicBands
