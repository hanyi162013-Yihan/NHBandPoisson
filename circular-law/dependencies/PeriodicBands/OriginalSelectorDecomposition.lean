module

public import PeriodicBands.OriginalFairComponents

/-! # A fair selected component plus a complementary original-law measure

Every centered variance-one real law has a decomposition into a selected
fair mixture of two separated bounded conditional laws and a complementary
probability law. The selection mass is fixed, positive, and at most one half.
The independent-coordinate selector concentration step is not proved here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def fairComponentMixture (νpos νneg : Measure ℝ) : Measure ℝ :=
  (2 : ENNReal)⁻¹ • νpos + (2 : ENNReal)⁻¹ • νneg

theorem fairComponentMixture_probability (νpos νneg : Measure ℝ)
    [IsProbabilityMeasure νpos] [IsProbabilityMeasure νneg] :
    IsProbabilityMeasure (fairComponentMixture νpos νneg) := by
  constructor
  simp only [fairComponentMixture, Measure.add_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem equalMassComponent_eq_scaled_fair (μ : Measure ℝ) (s t : Set ℝ) (p : ENNReal) :
    equalMassComponent μ s t p = (2 * p) • fairComponentMixture μ[|s] μ[|t] := by
  have hc : (2 * p) * (2 : ENNReal)⁻¹ = p := by
    calc
      _ = ((2 : ENNReal) * 2⁻¹) * p := by ac_rfl
      _ = p := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  simp only [fairComponentMixture, smul_add, smul_smul, hc, equalMassComponent]

theorem finite_measure_eq_mass_smul_cond (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h0 : μ univ ≠ 0) : μ = μ univ • μ[|univ] := by
  rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top μ univ),
    one_smul, Measure.restrict_univ]

theorem probability_submeasure_complement (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    (hν : ν ≤ μ) (hMass : ν univ < 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ μ = ν + (1 - ν univ) • ρ := by
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  have hSub : (μ - ν) univ = 1 - ν univ := by
    rw [Measure.sub_apply MeasurableSet.univ hν, measure_univ]
  have h0 : (μ - ν) univ ≠ 0 := by
    rw [hSub]
    exact ne_of_gt (tsub_pos_iff_lt.mpr hMass)
  refine ⟨(μ - ν)[|univ], cond_isProbabilityMeasure h0, ?_⟩
  calc
    μ = ν + (μ - ν) := by rw [add_comm, Measure.sub_add_cancel_of_le hν]
    _ = ν + (1 - ν univ) • (μ - ν)[|univ] := by
      have hFactor := finite_measure_eq_mass_smul_cond (μ - ν) h0
      rw [hSub] at hFactor
      exact congrArg (fun τ => ν + τ) hFactor

theorem RealEntryLaw.original_selector_decomposition (L : RealEntryLaw) :
    ∃ ap bp an bn : ℝ, ∃ θ : ENNReal, ∃ ρ : Measure ℝ,
      0 < ap ∧ ap ≤ bp ∧ an ≤ bn ∧ bn < 0 ∧ 0 < θ ∧ θ ≤ (2 : ENNReal)⁻¹ ∧
      IsProbabilityMeasure L.law[|Icc ap bp] ∧ IsProbabilityMeasure L.law[|Icc an bn] ∧
      IsProbabilityMeasure ρ ∧ L.law =
        θ • fairComponentMixture L.law[|Icc ap bp] L.law[|Icc an bn] + (1 - θ) • ρ := by
  obtain ⟨ap, bp, an, bn, p, hap, habp, habn, hbn, hp, hpBound, hPos, hNeg, hLe, hMass⟩ :=
    L.separated_equal_mass_components
  have hHalf : 2 * p ≤ (2 : ENNReal)⁻¹ := by
    calc
      _ ≤ 2 * (1 / 4 : ENNReal) := by gcongr
      _ = (2 : ENNReal)⁻¹ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num
  have hSmall : equalMassComponent L.law (Icc ap bp) (Icc an bn) p univ < 1 := by
    rw [hMass]
    exact hHalf.trans_lt (by norm_num)
  obtain ⟨ρ, hρ, hSplit⟩ := probability_submeasure_complement L.law _ hLe hSmall
  refine ⟨ap, bp, an, bn, 2 * p, ρ, hap, habp, habn, hbn,
    ENNReal.mul_pos (by norm_num) hp.ne', hHalf, hPos, hNeg, hρ, ?_⟩
  rw [hMass, equalMassComponent_eq_scaled_fair] at hSplit
  exact hSplit

end PeriodicBands
