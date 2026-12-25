module

public import NHBandPoisson.GibbsConcentration

/-! The supremum norm on cyclic increments gives the maximum log step. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {ℓ : ℕ}

theorem incrementNorm_le_iff_mem_cube {η : ℝ} (hη : 0≤η) (y : RingIncrements ℓ) :
    ‖y.val‖≤η ↔ y∈incrementCube ℓ η := by
  exact (pi_norm_le_iff_of_nonneg hη).trans (by simp [incrementCube,Real.norm_eq_abs])

theorem incrementNorm_sub_le_sum_abs (y u : RingIncrements ℓ) :
    ‖y.val‖-‖u.val‖≤∑ i, |y.val i-u.val i| := by
  refine (norm_sub_norm_le _ _).trans ?_
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))).mpr
  intro i
  change |y.val i-u.val i|≤_
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (y.val j-u.val j)) (Finset.mem_univ i)

end NHBandPoisson
