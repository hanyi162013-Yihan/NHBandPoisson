module

public import NHBandPoisson.CyclicBlockGeometry

/-! A periodic increment array admits a primitive exactly when its
sum vanishes. -/

@[expose] public section

open scoped Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {E : Type*} [AddCommGroup E]
local notation "J" => Fin (l+1)

def crossoverCyclicPrimitive (X : J→E) (i : J) : E :=
  ∑ j ∈ Finset.range i.val, X (Fin.ofNat (l+1) j)

set_option maxHeartbeats 4200000 in
theorem crossoverCyclicPrimitive_difference (X : J→E) (hX : ∑ i,X i=0) (i : J) :
    crossoverCyclicPrimitive X (finRotate (l+1) i)-crossoverCyclicPrimitive X i=X i := by
  have hVal : (finRotate (l+1) i).val=(i.val+1)%(l+1) := by
    rw [finRotate_apply,Fin.val_add,Fin.val_one']
    exact Nat.add_mod_mod _ _ _
  have hI : Fin.ofNat (l+1) i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  by_cases hi : i.val+1<l+1
  · unfold crossoverCyclicPrimitive
    rw [hVal,Nat.mod_eq_of_lt hi,Finset.sum_range_succ,hI,add_sub_cancel_left]
  · have hLast : i.val+1=l+1 := by have := i.isLt; omega
    have hTotal : (∑ j ∈ Finset.range (l+1), X (Fin.ofNat (l+1) j))=0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [show ∀ r : J, Fin.ofNat (l+1) r.val=r from fun r ↦ Fin.ext (Nat.mod_eq_of_lt r.isLt)] using hX
    have h : (∑ j ∈ Finset.range (i.val+1), X (Fin.ofNat (l+1) j))=0 := by
      rw [show Finset.range (i.val+1)=Finset.range (l+1) from congrArg Finset.range hLast]
      exact hTotal
    rw [Finset.sum_range_succ,hI] at h
    unfold crossoverCyclicPrimitive
    rw [hVal,hLast,Nat.mod_self,Finset.range_zero,Finset.sum_empty,zero_sub]
    apply eq_of_sub_eq_zero
    rw [show -(∑ j ∈ Finset.range i.val, X (Fin.ofNat (l+1) j))-X i=
        -((∑ j ∈ Finset.range i.val, X (Fin.ofNat (l+1) j))+X i) by abel,h,neg_zero]

end NHBandPoisson
