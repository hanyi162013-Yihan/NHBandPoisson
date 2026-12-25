module

public import PeriodicBands.ComplexVarianceProfileMatrix
public import PeriodicBands.OriginalFixedRegularizationLimit

/-! # Exact scalar-shift and row-array identities for complex profile matrices -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem complexVarianceProfileMatrix_negative_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (z : ℂ) (x : ι × ι → ℂ) :
    complexVarianceProfileMatrix S (Matrix.scalar ι (-z)) x =
      complexVarianceProfileMatrix S 0 x - Matrix.scalar ι z := by
  ext i j
  simp only [complexVarianceProfileMatrix, Matrix.zero_apply, add_zero, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

theorem complex_profile_flat_eq_random {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (x : ι × ι → ℂ) :
    complexVarianceProfileMatrix S 0 x = randomMatrix S (Function.curry x) := by
  ext i j
  simp only [complexVarianceProfileMatrix, Matrix.zero_apply, add_zero, randomMatrix, Function.curry_apply]

end PeriodicBands
