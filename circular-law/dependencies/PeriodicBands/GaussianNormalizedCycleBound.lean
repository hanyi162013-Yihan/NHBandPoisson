module

public import PeriodicBands.GaussianShiftSharedActivity
public import PeriodicBands.NormalizedShiftGramBound
public import PeriodicBands.KernelCycleActivityBound
public import PeriodicBands.MatchingVarianceMask

/-! # The explicit Gaussian weighted-cycle budget for a normalized substochastic noise profile plus a partial matching shift -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

theorem gaussian_normalized_shift_cycle_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D : Matrix ι ι ℝ) (hV : ∀ i j, 0 ≤ V i j) (hD : ∀ i j, 0 ≤ D i j)
    (hVRow : ∀ i, (∑ j, V i j) ≤ 1) (hVCol : ∀ j, (∑ i, V i j) ≤ 1)
    (hDRow : ∀ i, (∑ j, D i j) ≤ 1) (hDCol : ∀ j, (∑ i, D i j) ≤ 1)
    (hOrth : ∀ i j, i ≠ j → (∑ a, D i a * D j a) = 0)
    {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hEntry : ∀ i j, V i j ≤ ε)
    (hN : 0 < Fintype.card ι) (hPositive : 0 < Matrix.permanent (normalizedAddedProfile V D τ))
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    let T := normalizedAddedProfile V D τ
    let k := gaussianShiftFourthProfile V D τ
    let hT := normalized_shift_profile_nonneg V D hV hD hτ
    0 ≤ Real.log (pairCycleExpectation T hT hPositive k) / Fintype.card ι ∧
    Real.log (pairCycleExpectation T hT hPositive k) / Fintype.card ι ≤
      Real.log 3 / (L : ℝ) + (-2 * Real.log (Matrix.permanent T) / Fintype.card ι) / m +
        (3 : ℝ) ^ m * (2 + 2 ^ L) * ε / m := by
  dsimp only
  have hBounds := gaussian_shift_fourth_profile_bounds V D hV hD hτ
  exact weighted_pair_cycle_normalized_kernel_bound _ _
    (normalized_shift_profile_nonneg V D hV hD hτ) hN hPositive
    (normalized_shift_profile_row_bound V D hVRow hDRow hτ)
    (fun j => (normalized_shift_profile_column_bound V D hVCol hDCol hτ j).trans (by norm_num : (1 : ℝ) ≤ 2))
    (fun i j => (hBounds i j).1) (by norm_num) (fun i j => (hBounds i j).2) hε
    (normalized_shift_alternating_kernel_entry V D hV hD hVRow hDRow hε hτ hEntry hOrth)
    (gaussian_shift_shared_activity_bound V D hV hD hVRow hDRow hε hτ hEntry) hL hm

end PeriodicBands
