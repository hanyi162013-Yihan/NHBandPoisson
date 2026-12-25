module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! Exterior signs for reversing the two Gaussian contraction channels. -/

@[expose] public section

namespace NHBandPoisson

open ExteriorAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem exteriorGenerator_swap (x y : V) :
    ι R x * ι R y = -(ι R y * ι R x) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap x y)

theorem exteriorGenerator_mul_two_commute (x y z : V) :
    Commute (ι R x) (ι R y * ι R z) := by
  change ι R x * (ι R y * ι R z) = (ι R y * ι R z) * ι R x
  calc
    _ = -(ι R y * ι R x) * ι R z := by
      rw [← mul_assoc,exteriorGenerator_swap x y]
    _ = -(ι R y * (ι R x * ι R z)) := by rw [neg_mul,mul_assoc]
    _ = _ := by rw [exteriorGenerator_swap x z,mul_neg,neg_neg,mul_assoc]

theorem exteriorGenerator_pair_commute (a b c d : V) :
    Commute (ι R a * ι R b) (ι R c * ι R d) :=
  (exteriorGenerator_mul_two_commute a c d).mul_left
    (exteriorGenerator_mul_two_commute b c d)

theorem exteriorGenerator_pair_sq_zero (x y : V) :
    (ι R x * ι R y)^2 = 0 := by
  rw [pow_two,mul_assoc,← mul_assoc (ι R y) (ι R x),exteriorGenerator_swap y x]
  simp only [neg_mul,mul_neg]
  rw [mul_assoc (ι R x) (ι R y) (ι R y),ι_sq_zero,mul_zero,mul_zero,neg_zero]

/-- The three odd interchanges in a Gaussian contraction contribute one minus sign. -/
theorem exteriorGenerator_quartic_exchange (a b c d : V) :
    (ι R a * ι R b) * (ι R c * ι R d) =
      -((ι R a * ι R d) * (ι R c * ι R b)) := by
  calc
    _ = ι R a * ((ι R c * ι R d) * ι R b) := by
      rw [mul_assoc,(exteriorGenerator_mul_two_commute b c d).eq]
    _ = ι R a * (-(ι R d * ι R c) * ι R b) := by rw [exteriorGenerator_swap c d]
    _ = _ := by simp only [neg_mul,mul_neg,mul_assoc]

end NHBandPoisson
