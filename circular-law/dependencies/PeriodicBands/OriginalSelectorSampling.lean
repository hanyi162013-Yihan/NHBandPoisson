module

public import PeriodicBands.IndependentSelectorSampling

/-! # Exact selector sampling of the original fixed entry law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem RealEntryLaw.original_selector_sampling (L : RealEntryLaw) :
    ∃ ap bp an bn : ℝ, ∃ p : unitInterval, ∃ ρ : Measure ℝ,
      0 < ap ∧ ap ≤ bp ∧ an ≤ bn ∧ bn < 0 ∧ 0 < (p : ℝ) ∧ (p : ℝ) ≤ 1 / 2 ∧
      IsProbabilityMeasure L.law[|Icc ap bp] ∧ IsProbabilityMeasure L.law[|Icc an bn] ∧
      IsProbabilityMeasure ρ ∧ MeasurePreserving independentSelectorSample
        ((selectorAuxMeasure p L.law[|Icc ap bp] L.law[|Icc an bn] ρ).prod
          (bernoulliMeasure true false fairChoiceParameter)) L.law := by
  obtain ⟨ap, bp, an, bn, θ, ρ, hap, habp, habn, hbn, hθ, hθHalf, hPos, hNeg, hρ, hSplit⟩ :=
    L.original_selector_decomposition
  have hθTop : θ ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (2 : ENNReal)⁻¹ ≠ ⊤) hθHalf
  have hθ1 : θ ≤ 1 := hθHalf.trans (by norm_num)
  have hθReal1 : θ.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hθ1)
  let p : unitInterval := ⟨θ.toReal, ENNReal.toReal_nonneg, hθReal1⟩
  have hpθ : (unitInterval.toNNReal p : ENNReal) = θ := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) hθTop).mp
    simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal]
    rfl
  have hpComp : (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) = 1 - θ := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      ENNReal.toReal_sub_of_le hθ1 (by norm_num), ENNReal.toReal_one]
    rfl
  have hpHalf : (p : ℝ) ≤ 1 / 2 := by
    have hh := ENNReal.toReal_mono (by norm_num : (2 : ENNReal)⁻¹ ≠ ⊤) hθHalf
    simpa [p] using hh
  refine ⟨ap, bp, an, bn, p, ρ, hap, habp, habn, hbn,
    ENNReal.toReal_pos hθ.ne' hθTop, hpHalf, hPos, hNeg, hρ, ?_⟩
  letI := hPos
  letI := hNeg
  letI := hρ
  refine ⟨independentSelectorSample_measurable, ?_⟩
  rw [independentSelectorSample_map, hpθ, hpComp]
  exact hSplit.symm

theorem original_selector_product_sampling {ι : Type*} [Fintype ι]
    (L : RealEntryLaw) (p : unitInterval) (νpos νneg ρ : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] [IsProbabilityMeasure ρ]
    (hSample : MeasurePreserving independentSelectorSample
      ((selectorAuxMeasure p νpos νneg ρ).prod (bernoulliMeasure true false fairChoiceParameter)) L.law) :
    MeasurePreserving (fun x : ι → SelectorAux × Bool => fun i => independentSelectorSample (x i))
      (Measure.pi (fun _ : ι => (selectorAuxMeasure p νpos νneg ρ).prod
        (bernoulliMeasure true false fairChoiceParameter)))
      (Measure.pi (fun _ : ι => L.law)) :=
  measurePreserving_pi _ _ (fun _ => hSample)

end PeriodicBands
