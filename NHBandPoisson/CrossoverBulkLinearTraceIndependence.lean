module

public import NHBandPoisson.CrossoverBulkPhysicalTraceSplit

/-! The retained linear fields are independent of the actual radial
and compact matrices in the determinant stencil. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

set_option maxHeartbeats 2200000 in
theorem ginibreRingScalarDeterminantTerms_linear_eq_of_linear_fields
    (a : ℂ) (R R' R₁ V V' V₁ : J→M) (A A' B : J→Block) (c : Fin 9) :
    (ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B c).linear=
      (ginibreRingScalarDeterminantTerms a R' R₁ V' V₁ A' B c).linear := by
  fin_cases c <;>
    simp only [GinibreShiftedTensorTerm.linear, GinibreShiftedTensorTerm.embed,
      ginibreRingScalarDeterminantTerms,Matrix.cons_val_zero',Matrix.cons_val_succ']
  all_goals congr 1

end NHBandPoisson
