module

public import NHBandPoisson.CrossoverPositiveCriticalWordLists

/-! A coefficient in a product of free word series is a sum over the
prefix and suffix splits of the requested word. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private def crossoverWordSplits {α : Type*} (w : List α) :
    Fin (w.length+1) ↪ FreeMonoid α×FreeMonoid α where
  toFun i := (FreeMonoid.ofList (w.take i.val),FreeMonoid.ofList (w.drop i.val))
  inj' := by
    intro i j h
    apply Fin.ext
    have hL := congrArg (fun p : FreeMonoid α×FreeMonoid α ↦ (FreeMonoid.toList p.1).length) h
    simpa only [FreeMonoid.toList_ofList,List.length_take,
      min_eq_left (Nat.le_of_lt_succ i.isLt),min_eq_left (Nat.le_of_lt_succ j.isLt)] using hL

private theorem crossoverWordSplits_mem {α : Type*} (w : List α) (p : FreeMonoid α×FreeMonoid α) :
    p∈Finset.univ.map (crossoverWordSplits w) ↔ p.1*p.2=FreeMonoid.ofList w := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    change FreeMonoid.ofList (w.take i.val)*FreeMonoid.ofList (w.drop i.val)=FreeMonoid.ofList w
    have he : FreeMonoid.toList (FreeMonoid.ofList (w.take i.val)*FreeMonoid.ofList (w.drop i.val))=
        FreeMonoid.toList (FreeMonoid.ofList w) := by
      simp [FreeMonoid.toList_mul,List.take_append_drop]
    simpa only [FreeMonoid.ofList_toList] using congrArg FreeMonoid.ofList he
  · rintro h
    obtain ⟨u,v⟩ := p
    have he : FreeMonoid.toList u++FreeMonoid.toList v=w := by
      simpa only [FreeMonoid.toList_mul,FreeMonoid.toList_ofList] using congrArg FreeMonoid.toList h
    have hl : (FreeMonoid.toList u).length < w.length+1 := by
      rw [← he,List.length_append]
      omega
    refine Finset.mem_map.mpr ⟨⟨(FreeMonoid.toList u).length,hl⟩,Finset.mem_univ _,?_⟩
    ext
    · change FreeMonoid.ofList (w.take (FreeMonoid.toList u).length)=u
      rw [← he,List.take_left,FreeMonoid.ofList_toList]
    · change FreeMonoid.ofList (w.drop (FreeMonoid.toList u).length)=v
      rw [← he,List.drop_left,FreeMonoid.ofList_toList]

theorem coeff_mul_crossoverFreeWord {R α : Type*} [Semiring R]
    (x y : MonoidAlgebra R (FreeMonoid α)) (w : List α) :
    (x*y).coeff (FreeMonoid.ofList w)=
      ∑ i : Fin (w.length+1),x.coeff (FreeMonoid.ofList (w.take i.val))*
        y.coeff (FreeMonoid.ofList (w.drop i.val)) := by
  rw [MonoidAlgebra.coeff_mul_antidiag x y _ (Finset.univ.map (crossoverWordSplits w))
    (fun {p} ↦ crossoverWordSplits_mem w p),Finset.sum_map]
  rfl

end NHBandPoisson
