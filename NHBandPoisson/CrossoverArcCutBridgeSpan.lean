module

public import NHBandPoisson.CrossoverArcChronologicalCut

/-! Either cyclic cut has the same bridge span after restoring the
common chronological interior tuple and the exterior time. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

local notation "Y[" n "]" => (Fin (2*n+1)→ℝ)
local notation "V[" n "]" => (Fin (2*(n+1))→ℝ)

def crossoverArcInteriorSecondIndex (n : ℕ) (i : Fin n) : Fin (2*n+1) :=
  (crossoverArcOrderedPairRight n i).castSucc

def crossoverArcCyclicInteriorGapA (n : ℕ) (t : Y[n]) : ℝ :=
  ∑ i : Fin n, (t (crossoverArcInteriorSecondIndex n i)-
    t (crossoverArcInteriorMarkIndex n i.castSucc))

theorem continuous_crossoverArcCyclicInteriorGapA (n : ℕ) :
    Continuous (crossoverArcCyclicInteriorGapA n) := by
  unfold crossoverArcCyclicInteriorGapA
  exact continuous_finsetSum _ fun _ _ ↦ (continuous_apply _).sub (continuous_apply _)

private theorem crossoverArcOrderedBridgeSpan_eq_sum {n : ℕ} (reverse : Bool) (t : V[n])
    (ht : ∀ i, t i∈Icc (0:ℝ) 1) :
    crossoverArcOrderedBridgeSpan reverse t =
      ∑ i : Fin (n+1), (t (if !reverse then crossoverArcOrderedPairRight (n+1) i
        else crossoverArcOrderedPairLeft (n+1) i)-
        t (if reverse then crossoverArcOrderedPairRight (n+1) i else crossoverArcOrderedPairLeft (n+1) i)) := by
  unfold crossoverArcOrderedBridgeSpan crossoverArcOrderedBridgeEnd crossoverArcOrderedBridgeStart
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [projIcc_of_mem zero_le_one (ht _),projIcc_of_mem zero_le_one (ht _)]

theorem crossoverArcOrderedBridgeSpan_snoc (n : ℕ) (t : Y[n]) (y : ℝ)
    (ht : ∀ i, Fin.snoc (α:=fun _ ↦ ℝ) t y i∈Icc (0:ℝ) 1) :
    crossoverArcOrderedBridgeSpan (n:=n+1) false (Fin.snoc t y) =
      crossoverArcCyclicInteriorGapA n t+(y-t (Fin.last (2*n))) := by
  let P (i : Fin (n+1)) := t (crossoverArcInteriorMarkIndex n i)
  let Q (i : Fin n) := t (crossoverArcInteriorSecondIndex n i)
  have hP (i : Fin (n+1)) : Fin.snoc (α:=fun _ ↦ ℝ) t y (crossoverArcOrderedPairLeft (n+1) i)=P i := by
    rw [← crossoverArcInteriorMarkIndex_castSucc,Fin.snoc_castSucc]
  have hQ (i : Fin n) : Fin.snoc (α:=fun _ ↦ ℝ) t y
      (crossoverArcOrderedPairRight (n+1) i.castSucc)=Q i := by
    rw [← show (crossoverArcInteriorSecondIndex n i).castSucc=
      crossoverArcOrderedPairRight (n+1) i.castSucc from Fin.ext rfl,Fin.snoc_castSucc]
  have hLast : crossoverArcOrderedPairRight (n+1) (Fin.last n)=Fin.last (2*n+1) := Fin.ext rfl
  rw [crossoverArcOrderedBridgeSpan_eq_sum (n:=n) false _ ht]
  simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Finset.sum_sub_distrib,hP]
  rw [Fin.sum_univ_castSucc (fun i ↦ Fin.snoc (α:=fun _ ↦ ℝ) t y (crossoverArcOrderedPairRight (n+1) i)),
    Fin.sum_univ_castSucc P]
  simp only [hQ,hLast,Fin.snoc_last]
  have hP₀ : P (Fin.last n)=t (Fin.last (2*n)) := by
    simp [P,crossoverArcInteriorMarkIndex_last]
  rw [hP₀]
  change (∑ i,Q i)+y-((∑ i : Fin n,P i.castSucc)+t (Fin.last (2*n))) =
    (∑ i : Fin n, (Q i-P i.castSucc))+(y-t (Fin.last (2*n)))
  rw [Finset.sum_sub_distrib]
  ring

theorem crossoverArcOrderedBridgeSpan_cons (n : ℕ) (t : Y[n]) (y : ℝ)
    (ht : ∀ i, Fin.cons (α:=fun _ ↦ ℝ) y t i∈Icc (0:ℝ) 1) :
    crossoverArcOrderedBridgeSpan (n:=n+1) true (Fin.cons y t) =
      crossoverArcCyclicInteriorGapA n t+(y-t (Fin.last (2*n))) := by
  let P (i : Fin (n+1)) := t (crossoverArcInteriorMarkIndex n i)
  let Q (i : Fin n) := t (crossoverArcInteriorSecondIndex n i)
  have hP (i : Fin (n+1)) : Fin.cons (α:=fun _ ↦ ℝ) y t (crossoverArcOrderedPairRight (n+1) i)=P i := by
    rw [← crossoverArcInteriorMarkIndex_succ,Fin.cons_succ]
  have hQ (i : Fin n) : Fin.cons (α:=fun _ ↦ ℝ) y t
      (crossoverArcOrderedPairLeft (n+1) i.succ)=Q i := by
    rw [← show (crossoverArcInteriorSecondIndex n i).succ=crossoverArcOrderedPairLeft (n+1) i.succ
      from Fin.ext rfl,Fin.cons_succ]
  have hFirst : crossoverArcOrderedPairLeft (n+1) 0=0 := Fin.ext rfl
  rw [crossoverArcOrderedBridgeSpan_eq_sum (n:=n) true _ ht]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true,Finset.sum_sub_distrib,hP]
  rw [Fin.sum_univ_succ (fun i ↦ Fin.cons (α:=fun _ ↦ ℝ) y t (crossoverArcOrderedPairLeft (n+1) i)),
    Fin.sum_univ_castSucc P]
  simp only [hQ,hFirst,Fin.cons_zero]
  have hP₀ : P (Fin.last n)=t (Fin.last (2*n)) := by
    simp [P,crossoverArcInteriorMarkIndex_last]
  rw [hP₀]
  change y+(∑ i,Q i)-((∑ i : Fin n,P i.castSucc)+t (Fin.last (2*n))) =
    (∑ i : Fin n, (Q i-P i.castSucc))+(y-t (Fin.last (2*n)))
  rw [Finset.sum_sub_distrib]
  ring

end NHBandPoisson
