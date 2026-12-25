module

public import NHBandPoisson.CrossoverPositiveCriticalTraceWords
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! A computable list of rational trace words represents the
noncommutative coefficients. Products concatenate words and
multiply their scalar coefficients. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

abbrev CrossoverPositiveWordList := List (ℚ×List (Fin 6))

local notation "L" => CrossoverPositiveWordList
local notation "A" => CrossoverPositiveWordAlgebra

noncomputable def crossoverPositiveWordListValue (a : L) : A :=
  (a.map fun p ↦ MonoidAlgebra.single (FreeMonoid.ofList p.2) p.1).sum

def crossoverPositiveWordListScale (c : ℚ) (a : L) : L :=
  a.map fun p ↦ (c*p.1,p.2)

def crossoverPositiveWordListMul (a b : L) : L :=
  a.flatMap fun p ↦ b.map fun q ↦ (p.1*q.1,p.2++q.2)

theorem crossoverPositiveWordListValue_append (a b : L) :
    crossoverPositiveWordListValue (a++b)=crossoverPositiveWordListValue a+crossoverPositiveWordListValue b := by
  simp [crossoverPositiveWordListValue,List.sum_append]

theorem crossoverPositiveWordListValue_scale (c : ℚ) (a : L) :
    crossoverPositiveWordListValue (crossoverPositiveWordListScale c a)=c • crossoverPositiveWordListValue a := by
  induction a with
  | nil => simp [crossoverPositiveWordListValue,crossoverPositiveWordListScale]
  | cons p a ih =>
    change MonoidAlgebra.single (FreeMonoid.ofList p.2) (c*p.1)+
      crossoverPositiveWordListValue (crossoverPositiveWordListScale c a)=
        c • (MonoidAlgebra.single (FreeMonoid.ofList p.2) p.1+crossoverPositiveWordListValue a)
    rw [ih,smul_add,MonoidAlgebra.smul_single,smul_eq_mul]

private theorem crossoverPositiveWordListValue_map_mul (p : ℚ×List (Fin 6)) (b : L) :
    crossoverPositiveWordListValue (b.map fun q ↦ (p.1*q.1,p.2++q.2))=
      MonoidAlgebra.single (FreeMonoid.ofList p.2) p.1*crossoverPositiveWordListValue b := by
  induction b with
  | nil => simp [crossoverPositiveWordListValue]
  | cons q b ih =>
    change MonoidAlgebra.single (FreeMonoid.ofList (p.2++q.2)) (p.1*q.1)+
      crossoverPositiveWordListValue (b.map fun q ↦ (p.1*q.1,p.2++q.2))=
      MonoidAlgebra.single (FreeMonoid.ofList p.2) p.1*
        (MonoidAlgebra.single (FreeMonoid.ofList q.2) q.1+crossoverPositiveWordListValue b)
    rw [ih,mul_add,MonoidAlgebra.single_mul_single]
    rfl

theorem crossoverPositiveWordListValue_mul (a b : L) :
    crossoverPositiveWordListValue (crossoverPositiveWordListMul a b)=
      crossoverPositiveWordListValue a*crossoverPositiveWordListValue b := by
  induction a with
  | nil => simp [crossoverPositiveWordListMul,crossoverPositiveWordListValue]
  | cons p a ih =>
    change crossoverPositiveWordListValue ((b.map fun q ↦ (p.1*q.1,p.2++q.2))++
      crossoverPositiveWordListMul a b)=
      (MonoidAlgebra.single (FreeMonoid.ofList p.2) p.1+crossoverPositiveWordListValue a)*
        crossoverPositiveWordListValue b
    rw [crossoverPositiveWordListValue_append,crossoverPositiveWordListValue_map_mul,ih,add_mul]

def crossoverPositiveWordListProduct (a b : ℕ→L) (j : ℕ) : L :=
  (List.range (j+1)).flatMap fun i ↦ crossoverPositiveWordListMul (a i) (b (j-i))

private theorem crossoverPositiveWordListValue_flatMap {D : Type*} (f : D→L) (d : List D) :
    crossoverPositiveWordListValue (d.flatMap f)=(d.map fun i ↦ crossoverPositiveWordListValue (f i)).sum := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    rw [List.flatMap_cons,crossoverPositiveWordListValue_append,ih,List.map_cons,List.sum_cons]

theorem crossoverPositiveWordListValue_product (a b : ℕ→L) (j : ℕ) :
    crossoverPositiveWordListValue (crossoverPositiveWordListProduct a b j)=
      ∑ p∈Finset.antidiagonal j,crossoverPositiveWordListValue (a p.1)*crossoverPositiveWordListValue (b p.2) := by
  unfold crossoverPositiveWordListProduct
  rw [crossoverPositiveWordListValue_flatMap]
  simp only [crossoverPositiveWordListValue_mul]
  have hRange (n : ℕ) (f : ℕ→A) : ((List.range n).map f).sum=∑ i∈Finset.range n,f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,List.sum_append,Finset.sum_range_succ,ih]
  rw [hRange]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l ↦ crossoverPositiveWordListValue (a i)*crossoverPositiveWordListValue (b l)) j).symm

end NHBandPoisson
