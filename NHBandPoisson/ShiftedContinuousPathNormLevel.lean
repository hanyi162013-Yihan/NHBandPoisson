module

public import Mathlib.Topology.ContinuousMap.Compact

/-! Along a line in continuous path space, a norm level has at most
two points unless the level is attained where the direction vanishes. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

theorem exists_abs_apply_eq_norm {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f : C(T, ℝ)) : ∃ t, |f t| = ‖f‖ := by
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn (f := fun t ↦ |f t|)
    univ_nonempty f.continuous.abs.continuousOn
  refine ⟨t, le_antisymm ?_ ((ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun s ↦ ?_)⟩
  · simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t
  · rw [Real.norm_eq_abs]
    exact ht (mem_univ s)

private theorem exists_zero_direction_of_three_norm_levels
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T] (f g : C(T, ℝ))
    {u v w a : ℝ} (huv : u < v) (hvw : v < w) (hu : ‖f + u • g‖ = a)
    (hv : ‖f + v • g‖ = a) (hw : ‖f + w • g‖ = a) :
    ∃ t, g t = 0 ∧ |f t| = a := by
  obtain ⟨t, ht⟩ := exists_abs_apply_eq_norm (f + v • g)
  have hu' : |f t + u * g t| ≤ a := by
    simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, hu] using
      ContinuousMap.norm_coe_le_norm (f + u • g) t
  have hw' : |f t + w * g t| ≤ a := by
    simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, hw] using
      ContinuousMap.norm_coe_le_norm (f + w • g) t
  have hv' : |f t + v * g t| = a := by
    simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hv] using ht
  have hzero : g t = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h₁ := mul_lt_mul_of_neg_right huv hneg
      have h₂ := mul_lt_mul_of_neg_right hvw hneg
      by_cases h : 0 ≤ f t + v * g t
      · rw [abs_of_nonneg h] at hv'
        linarith only [h₁, hv', (abs_le.mp hu').2]
      · rw [abs_of_neg (lt_of_not_ge h)] at hv'
        linarith only [h₂, hv', (abs_le.mp hw').1]
    · have h₁ := mul_lt_mul_of_pos_right huv hpos
      have h₂ := mul_lt_mul_of_pos_right hvw hpos
      by_cases h : 0 ≤ f t + v * g t
      · rw [abs_of_nonneg h] at hv'
        linarith only [h₂, hv', (abs_le.mp hw').2]
      · rw [abs_of_neg (lt_of_not_ge h)] at hv'
        linarith only [h₁, hv', (abs_le.mp hu').1]
  exact ⟨t, hzero, by simpa only [hzero, mul_zero, add_zero] using hv'⟩

theorem finite_shiftedContinuousPath_norm_level
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f g : C(T, ℝ)) (a : ℝ) (hAvoid : ∀ t, g t = 0 → |f t| ≠ a) :
    {u : ℝ | ‖f + u • g‖ = a}.Finite := by
  let S := {u : ℝ | ‖f + u • g‖ = a}
  have hThree {u v w : ℝ} (huv : u < v) (hvw : v < w) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
      False := by
    obtain ⟨t, ht, he⟩ := exists_zero_direction_of_three_norm_levels f g huv hvw hu hv hw
    exact hAvoid t ht he
  rcases S.eq_empty_or_nonempty with hS | ⟨u, hu⟩
  · change S.Finite
    rw [hS]
    exact finite_empty
  · have hLeft : (S ∩ Iio u).Subsingleton := by
      intro x hx y hy
      rcases lt_trichotomy x y with h | h | h
      · exact (hThree h hy.2 hx.1 hy.1 hu).elim
      · exact h
      · exact (hThree h hx.2 hy.1 hx.1 hu).elim
    have hRight : (S ∩ Ioi u).Subsingleton := by
      intro x hx y hy
      rcases lt_trichotomy x y with h | h | h
      · exact (hThree hx.2 h hu hx.1 hy.1).elim
      · exact h
      · exact (hThree hy.2 h hu hy.1 hx.1).elim
    refine ((hLeft.finite.union hRight.finite).insert u).subset ?_
    intro x hx
    rcases lt_trichotomy x u with h | h | h
    · exact mem_insert_of_mem _ (Or.inl ⟨hx, h⟩)
    · exact mem_insert_iff.mpr (Or.inl h)
    · exact mem_insert_of_mem _ (Or.inr ⟨hx, h⟩)

end NHBandPoisson
