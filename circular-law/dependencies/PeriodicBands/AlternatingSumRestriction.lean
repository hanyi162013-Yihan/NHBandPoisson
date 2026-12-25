module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # Fixing either block of an alternating form preserves alternation in the other block -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

def alternatingSumLeft (f : M [⋀^(ι ⊕ κ)]→ₗ[R] N) (v : κ → M) : M [⋀^ι]→ₗ[R] N where
  toMultilinearMap :=
    { toFun := fun u => f (Sum.elim u v)
      map_update_add' := by
        intro inst u i x y
        exact congrArg (fun g : MultilinearMap R (fun _ : κ => M) N => g v)
          (f.toMultilinearMap.currySum.map_update_add u i x y)
      map_update_smul' := by
        intro inst u i c x
        exact congrArg (fun g : MultilinearMap R (fun _ : κ => M) N => g v)
          (f.toMultilinearMap.currySum.map_update_smul u i c x) }
  map_eq_zero_of_eq' := by
    intro u i j hij hne
    exact f.map_eq_zero_of_eq (Sum.elim u v) (i := Sum.inl i) (j := Sum.inl j) hij (Sum.inl_injective.ne hne)

def alternatingSumRight (f : M [⋀^(ι ⊕ κ)]→ₗ[R] N) (u : ι → M) : M [⋀^κ]→ₗ[R] N where
  toMultilinearMap := f.toMultilinearMap.currySum u
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    exact f.map_eq_zero_of_eq (Sum.elim u v) (i := Sum.inr i) (j := Sum.inr j) hij (Sum.inr_injective.ne hne)

end PeriodicBands
