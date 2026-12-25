module

public import NHBandPoisson.CrossoverPositiveCriticalWordLists
public import Mathlib.Data.List.Sort

/-! Sorting and collecting identical rational words preserves the
coefficient, while shortening the finite-rank arithmetic checks. -/

@[expose] public section

namespace NHBandPoisson

local notation "L" => CrossoverPositiveWordList
local notation "V" => crossoverPositiveWordListValue

def crossoverPositiveWordCode (w : List (Fin 6)) : ℕ :=
  w.foldl (fun x i ↦ 7*x+i.val+1) 0

def crossoverPositiveWordListCollect : L→L
  | [] => []
  | p::ps =>
    match crossoverPositiveWordListCollect ps with
    | [] => if p.1=0 then [] else [p]
    | q::qs =>
      if p.2=q.2 then
        if p.1+q.1=0 then qs else (p.1+q.1,p.2)::qs
      else
        if p.1=0 then q::qs else p::q::qs

def crossoverPositiveWordListCompact (a : L) : L :=
  crossoverPositiveWordListCollect (a.mergeSort (fun p q ↦
    crossoverPositiveWordCode p.2≤crossoverPositiveWordCode q.2))

private theorem val_cons (p : ℚ×List (Fin 6)) (a : L) :
    V (p::a)=MonoidAlgebra.single (FreeMonoid.ofList p.2) p.1+V a := rfl

private theorem crossoverPositiveWordListCollect_value (a : L) : V (crossoverPositiveWordListCollect a)=V a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    rw [crossoverPositiveWordListCollect,val_cons,← ih]
    cases h : crossoverPositiveWordListCollect a with
    | nil =>
      by_cases hp : p.1=0 <;> simp [hp,val_cons,crossoverPositiveWordListValue]
    | cons q b =>
      by_cases he : p.2=q.2
      · by_cases hz : p.1+q.1=0
        · simp only [he,ite_true,hz,val_cons]
          rw [← add_assoc,← MonoidAlgebra.single_add,hz,MonoidAlgebra.single_zero,zero_add]
        · simp only [he,ite_true,ite_eq_right hz,val_cons,MonoidAlgebra.single_add,add_assoc]
      · by_cases hz : p.1=0
        · simp only [ite_eq_right he,hz,ite_true,val_cons,MonoidAlgebra.single_zero,zero_add]
        · simp only [ite_eq_right he,ite_eq_right hz,val_cons]

theorem crossoverPositiveWordListCompact_value (a : L) : V (crossoverPositiveWordListCompact a)=V a := by
  unfold crossoverPositiveWordListCompact
  rw [crossoverPositiveWordListCollect_value]
  unfold crossoverPositiveWordListValue
  exact ((List.mergeSort_perm _ _).map _).sum_eq

end NHBandPoisson
