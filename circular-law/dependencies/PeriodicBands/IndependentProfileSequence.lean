module

public import PeriodicBands.UniformDysonBlocks
public import PeriodicBands.NormalizedOriginalResolvent

/-! # General doubly stochastic profile sequences with arbitrary matrix dimensions -/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

structure IndependentProfileSequence where
  size : ℕ → ℕ
  positive : ∀ n, 0 < size n
  S : (n : ℕ) → Matrix (Fin (size n)) (Fin (size n)) ℝ
  nonneg : ∀ n i j, 0 ≤ S n i j
  row_sum : ∀ n i, ∑ j, S n i j = 1
  col_sum : ∀ n j, ∑ i, S n i j = 1
  epsilon : ℕ → ℝ
  epsilon_nonneg : ∀ n, 0 ≤ epsilon n
  entry_le : ∀ n i j, S n i j ≤ epsilon n
  vanishing : Tendsto epsilon atTop (nhds 0)

theorem IndependentProfileSequence.nonempty (P : IndependentProfileSequence) (n : ℕ) :
    Nonempty (Fin (P.size n)) := Fin.pos_iff_nonempty.mp (P.positive n)

end PeriodicBands
