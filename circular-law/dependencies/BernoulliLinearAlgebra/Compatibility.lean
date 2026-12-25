module

public import Mathlib.Algebra.MvPolynomial.Basic

/-! Preserve the upstream exponent-first coefficient notation on mathlib 4.35. -/

@[expose] public section
scoped[LegacyMvPolynomial] notation "coeff" => (fun d p => AddMonoidAlgebra.coeff p d)
