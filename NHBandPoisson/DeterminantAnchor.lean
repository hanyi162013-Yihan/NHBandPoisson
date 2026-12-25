module

public import NHBandPoisson.DeterminantReductions
public import NHBandPoisson.DeterminantSpread

/-! Delete a deterministic anchor row even when its nonzero column
is a different index. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Relabel the row carrying the anchor, then delete it and its column.
The other output labels are relabeled by the very same swap. -/
theorem determinantMoment_delete_anchor (M : I → Matrix I I ℂ) (pin dropped : I)
    (h : M dropped = coordinateMoment pin 1) :
    determinantMoment M = determinantMoment (fun r : {j : I // j ≠ pin} ↦
      (M (Equiv.swap pin dropped r.val)).submatrix Subtype.val Subtype.val) := by
  let U := M ∘ Equiv.swap pin dropped
  have hu : U pin = coordinateMoment pin 1 := by simpa [U] using h
  have he : Function.update U pin (coordinateMoment pin 1) = U := by
    rw [← hu,Function.update_eq_self]
  simpa only [he,one_mul,U,Function.comp_apply,
      determinantMoment_permute_rows M (Equiv.swap pin dropped)] using
    determinantMoment_update_coordinate U pin 1

end NHBandPoisson
