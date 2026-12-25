module

public import PeriodicBands.OriginalDeterminantTail
public import PeriodicBands.FiniteFamilyFixedRadius
public import PeriodicBands.FiniteFamilyComplexSmallBall

/-! # All row-concentration constants extracted from the fixed original laws -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem OriginalOrthogonalRowBound.mono_parameter {F : Type*} {laws : F → RealEntryLaw}
    {ell L a a' : ℝ} (hSmall : OriginalOrthogonalRowBound laws ell L a) (hLe : a' ≤ a) :
    OriginalOrthogonalRowBound laws ell L a' := by
  intro w tags θ hθ b R hR r hr
  apply (measureReal_mono (h₂ := measure_ne_top _ _) ?_).trans
    ((hSmall w tags θ hθ b R hR r hr).trans ?_)
  · intro x hx
    exact lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hLe (Real.sqrt_nonneg _))
  · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num : (0 : ℝ) ≤ 3)
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hLe (Nat.cast_nonneg r))

structure OriginalDeterminantConstants {F : Type*} (laws : F → RealEntryLaw) (ell L : ℝ) where
  entryRadius : ℝ
  entryProbability : ℝ
  projectionRadius : ℝ
  scalarRadius : ℝ
  scalarBudget : ℝ
  entryRadius_pos : 0 < entryRadius
  entryProbability_pos : 0 < entryProbability
  entryProbability_lt_one : entryProbability < 1
  projectionRadius_pos : 0 < projectionRadius
  projectionRadius_le_one : projectionRadius ≤ 1
  scalarRadius_pos : 0 < scalarRadius
  scalarBudget_pos : 0 < scalarBudget
  entry_concentration : FixedEntryConcentration laws ell entryRadius entryProbability
  projection_concentration : OriginalOrthogonalRowBound laws ell L projectionRadius
  scalar_concentration : WeightedComplexPatternConcentration laws ell scalarRadius scalarBudget

theorem finite_family_original_determinant_constants {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    Nonempty (OriginalDeterminantConstants laws ell L) := by
  obtain ⟨δ, p, hδ, hp, hp1, hFixed⟩ := finite_family_weighted_fixed_radius_concentration laws hell
  obtain ⟨a, ha, hProjection⟩ := finite_family_original_orthogonal_row_bound laws hell hL
  obtain ⟨c, C, hc, hC, hScalar⟩ := finite_family_weighted_complex_smallBall laws hell
  refine ⟨⟨δ, p, min a 1, c, C, hδ, hp, hp1, lt_min ha (by norm_num), min_le_right _ _, hc, hC,
    hFixed, hProjection.mono_parameter (min_le_left _ _), hScalar⟩⟩

end PeriodicBands
