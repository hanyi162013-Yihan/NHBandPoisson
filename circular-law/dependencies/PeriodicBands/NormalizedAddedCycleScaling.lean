module

public import PeriodicBands.GaussianShiftSharedActivity
public import EllipticLaw.Section4.GibbsRowScaling

/-! # Normalizing the noise-plus-shift variance leaves its actual weighted permutation pair unchanged -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem pair_cycle_expectation_profile_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B k l : Profile ι) (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hZA : 0 < Matrix.permanent A) (hZB : 0 < Matrix.permanent B)
    (hAB : A = B) (hkl : k = l) :
    pairCycleExpectation A hA hZA k = pairCycleExpectation B hB hZB l := by
  subst B
  subst l
  rfl

theorem added_profile_permanent_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    {τ : ℝ} (hτ : 0 ≤ τ) (hPositive : 0 < Matrix.permanent V) :
    0 < Matrix.permanent (V + τ • D) := by
  exact hPositive.trans_le (permanent_mono V (V + τ • D) hV (fun i j => by
    change V i j ≤ V i j + τ * D i j
    exact le_add_of_nonneg_right (mul_nonneg hτ (hD i j))))

theorem normalized_added_pair_cycle_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D k : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    {τ : ℝ} (hτ : 0 ≤ τ) (hPositive : 0 < Matrix.permanent (V + τ • D))
    (hNormalized : 0 < Matrix.permanent (normalizedAddedProfile V D τ)) :
    pairCycleExpectation (normalizedAddedProfile V D τ)
        (normalized_shift_profile_nonneg V D hV hD hτ) hNormalized k =
      pairCycleExpectation (V + τ • D)
        (fun i j => add_nonneg (hV i j) (mul_nonneg hτ (hD i j))) hPositive k := by
  apply pairCycleExpectation_row_scaling (V + τ • D) (normalizedAddedProfile V D τ) k
    (fun _ => (1 + τ)⁻¹)
  · intro i
    exact inv_pos.mpr (by linarith)
  · intro i j
    rfl

end PeriodicBands
