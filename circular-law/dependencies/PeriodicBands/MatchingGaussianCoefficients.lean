module

public import PeriodicBands.MatchingVarianceMask
public import PeriodicBands.SingleShiftSecondMoment

/-! # The literal Gaussian noise and partial-matching deterministic shift satisfy the one-exceptional-entry representation -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def matchingGaussianShift {ι α : Type*} [DecidableEq α] (rows cols : ι → α) (z : ℂ) : Matrix ι ι ℂ :=
  fun i j => if rows i = cols j then -z else 0

def gaussianVarianceCoefficient {ι : Type*} (V : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  fun i j => (Real.sqrt (V i j) : ℂ)

theorem gaussian_variance_coefficient_norm {ι : Type*} (V : Matrix ι ι ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (i j : ι) : ‖gaussianVarianceCoefficient V i j‖ ^ 2 = V i j := by
  simp only [gaussianVarianceCoefficient, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (hV i j)

theorem matching_gaussian_shift_norm {ι α : Type*} [DecidableEq α]
    (rows cols : ι → α) (z : ℂ) (i j : ι) :
    ‖matchingGaussianShift rows cols z i j‖ ^ 2 = ‖z‖ ^ 2 * matchingVarianceMask rows cols i j := by
  unfold matchingGaussianShift matchingVarianceMask
  split_ifs <;> simp

theorem matching_gaussian_shift_exception {ι α : Type*} [Nonempty ι] [DecidableEq α]
    (rows cols : ι → α) (hCols : Function.Injective cols) (z : ℂ) :
    ∃ d : ι → ι, ∀ i j, j ≠ d i → matchingGaussianShift rows cols z i j = 0 := by
  classical
  have hRow (i : ι) : ∃ k : ι, ∀ j, j ≠ k → matchingGaussianShift rows cols z i j = 0 := by
    by_cases h : ∃ k, rows i = cols k
    · obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_⟩
      intro j hj
      exact if_neg (fun hEq => hj (hCols (hEq.symm.trans hk)))
    · refine ⟨Classical.arbitrary ι, ?_⟩
      intro j _
      exact if_neg (fun hj => h ⟨j, hj⟩)
  choose d hd using hRow
  exact ⟨d, hd⟩

end PeriodicBands
