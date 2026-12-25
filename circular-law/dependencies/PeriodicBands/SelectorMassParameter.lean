module

public import PeriodicBands.OriginalSelectorSampling

/-! # A common smaller selector mass can be used for every law in a finite family -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def selectorMassParameter (θ : ENNReal) (hθ : θ ≤ 1) : unitInterval :=
  ⟨θ.toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hθ)⟩

theorem selectorMassParameter_mass (θ : ENNReal) (hθ : θ ≤ 1) :
    (unitInterval.toNNReal (selectorMassParameter θ hθ) : ENNReal) = θ := by
  have ht : θ ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hθ
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) ht).mp
  simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal]
  rfl

theorem selectorMassParameter_complement (θ : ENNReal) (hθ : θ ≤ 1) :
    (unitInterval.toNNReal (unitInterval.symm (selectorMassParameter θ hθ)) : ENNReal) = 1 - θ := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    ENNReal.toReal_sub_of_le hθ (by norm_num), ENNReal.toReal_one]
  rfl

theorem selectorMassParameter_pos {θ : ENNReal} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < (selectorMassParameter θ hθ1 : ℝ) :=
  ENNReal.toReal_pos hθ.ne' (ne_top_of_le_ne_top (by norm_num) hθ1)

theorem smaller_fair_component_le (μ νpos νneg : Measure ℝ)
    {θ η : ENNReal} (hθη : θ ≤ η) (hη : η • fairComponentMixture νpos νneg ≤ μ) :
    θ • fairComponentMixture νpos νneg ≤ μ := by
  apply le_trans _ hη
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left hθη _

theorem sample_smaller_fair_component (L : RealEntryLaw) (νpos νneg : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg]
    {θ : ENNReal} (hθ : θ < 1) (hLe : θ • fairComponentMixture νpos νneg ≤ L.law) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      MeasurePreserving independentSelectorSample
        ((selectorAuxMeasure (selectorMassParameter θ hθ.le) νpos νneg ρ).prod
          (bernoulliMeasure true false fairChoiceParameter)) L.law := by
  letI := fairComponentMixture_probability νpos νneg
  have hMass : (θ • fairComponentMixture νpos νneg) univ = θ := by
    simp [Measure.smul_apply]
  obtain ⟨ρ, hρ, hSplit⟩ := probability_submeasure_complement L.law _ hLe (by simpa only [hMass] using hθ)
  letI := hρ
  refine ⟨ρ, hρ, independentSelectorSample_measurable, ?_⟩
  rw [independentSelectorSample_map, selectorMassParameter_mass, selectorMassParameter_complement]
  rw [hMass] at hSplit
  exact hSplit.symm

end PeriodicBands
