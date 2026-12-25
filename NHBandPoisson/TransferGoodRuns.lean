module

public import NHBandPoisson.TransferRelativeVariation
public import Mathlib.Data.List.TakeWhile

/-! Bound the derivative through arbitrary interruptions of good runs. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A list of transfer factors pays a bulk error proportional to its length
and a boundary cost proportional to one plus the number of bad factors. -/
theorem abs_transferVariation_le_badCount (K : Matrix I I ℝ) (l : List (TransferFactor I))
    (good : TransferFactor I → Bool) (c d ε B : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hε : 0 ≤ ε) (hk : ∀ i j, |K i j|≤d)
    (h : ∀ s ∈ l, ∀ i j, 0 ≤ s.matrix i j)
    (hrow : ∀ s ∈ l, good s → ∀ i j k, s.matrix k j ≤ c*s.matrix i j)
    (hcol : ∀ s ∈ l, good s → ∀ i j k, s.matrix i k ≤ c*s.matrix i j)
    (he : ∀ s ∈ l, good s → s.relativeError = ε)
    (herror : ∀ s ∈ l, good s → ∀ i j,
      |(s.derivative-transferCommutator K s.matrix) i j| ≤ s.relativeError*s.matrix i j)
    (hBad : ∀ s ∈ l, ¬good s → ∀ i j, |s.derivative i j| ≤ B*s.matrix i j) (i j : I) :
    let C := 2*(Fintype.card I : ℝ)*d*c
    |transferProductVariation l i j| ≤
      (ε*l.length+C+(B+C)*(l.countP (fun s ↦ !(good s))))*transferProduct l i j := by
  let C := 2*(Fintype.card I : ℝ)*d*c
  change |transferProductVariation l i j| ≤
    (ε*l.length+C+(B+C)*(l.countP (fun s ↦ !(good s))))*transferProduct l i j
  generalize hN : l.length=N
  induction N using Nat.strong_induction_on generalizing l i j with
  | h N ih =>
    let p := l.takeWhile good
    let r := l.dropWhile good
    have hl : p ++ r = l := List.takeWhile_append_dropWhile
    have hpMem {s : TransferFactor I} (hs : s ∈ p) : s ∈ l := hl ▸ List.mem_append_left r hs
    have hrMem {s : TransferFactor I} (hs : s ∈ r) : s ∈ l := hl ▸ List.mem_append_right p hs
    have hpGood (s : TransferFactor I) (hs : s ∈ p) : good s := List.mem_takeWhile_imp hs
    have hpNonneg (s : TransferFactor I) (hs : s ∈ p) := h s (hpMem hs)
    have hpDer (i j : I) : |transferProductVariation p i j| ≤
        (ε*p.length+C)*transferProduct p i j :=
      abs_transferGoodRunVariation_le K p c d ε hc hd hk hpNonneg
        (fun s hs ↦ hrow s (hpMem hs) (hpGood s hs))
        (fun s hs ↦ hcol s (hpMem hs) (hpGood s hs))
        (fun s hs ↦ he s (hpMem hs) (hpGood s hs))
        (fun s hs ↦ herror s (hpMem hs) (hpGood s hs)) i j
    have hpZero : p.countP (fun s ↦ !(good s))=0 := by
      exact List.countP_eq_zero.mpr (fun s hs ↦ by simp [hpGood s hs])
    cases hr : r with
    | nil =>
      have hpl : p=l := by simpa [hr] using hl
      rw [← hN,← hpl,hpZero,Nat.cast_zero,mul_zero,add_zero]
      exact hpDer i j
    | cons a t =>
      have hlt : t.length < N := by
        have hLen := List.length_dropWhile_le good l
        change r.length ≤ l.length at hLen
        rw [hr,List.length_cons,hN] at hLen
        omega
      have haMem : a ∈ l := hrMem (by rw [hr]; simp)
      have haBad : ¬good a := by
        have hh := List.head_dropWhile_not good (l := l) (by change r ≠ []; rw [hr]; simp)
        change good (r.head _) = false at hh
        simp only [hr,List.head_cons] at hh
        simp [hh]
      have htMem {s : TransferFactor I} (hs : s ∈ t) : s ∈ l :=
        hrMem (by rw [hr]; exact List.mem_cons_of_mem _ hs)
      have htNonneg (s : TransferFactor I) (hs : s ∈ t) := h s (htMem hs)
      have htDer (i j : I) := ih t.length hlt t htNonneg
        (fun s hs ↦ hrow s (htMem hs)) (fun s hs ↦ hcol s (htMem hs))
        (fun s hs ↦ he s (htMem hs)) (fun s hs ↦ herror s (htMem hs))
        (fun s hs ↦ hBad s (htMem hs)) i j rfl
      have haDer (i j : I) : |transferProductVariation [a] i j| ≤
          B*transferProduct [a] i j := by
        rw [transferProductVariation_singleton,transferProduct_singleton]
        exact hBad a haMem haBad i j
      have haNonneg (s : TransferFactor I) (hs : s ∈ [a]) := h s (by
        have hsa := List.mem_singleton.mp hs
        exact hsa.symm ▸ haMem)
      have hrNonneg (s : TransferFactor I) (hs : s ∈ r) := h s (hrMem hs)
      have hrDer (i j : I) : |transferProductVariation r i j| ≤
          (B+(ε*t.length+C+(B+C)*t.countP (fun s ↦ !(good s))))*transferProduct r i j := by
        rw [hr,show a::t=[a]++t from rfl]
        exact abs_transferProductVariation_append_le [a] t B _ haNonneg htNonneg haDer htDer i j
      refine (show |transferProductVariation l i j| ≤
          ((ε*p.length+C)+(B+(ε*t.length+C+(B+C)*t.countP (fun s ↦ !(good s)))))*
            transferProduct l i j from by
        rw [← hl]
        exact abs_transferProductVariation_append_le p r _ _ hpNonneg hrNonneg hpDer hrDer i j).trans ?_
      apply mul_le_mul_of_nonneg_right _ (transferProduct_apply_nonneg l h i j)
      have hcL : l.countP (fun s ↦ !(good s))=t.countP (fun s ↦ !(good s))+1 := by
        rw [← hl,List.countP_append,hpZero,zero_add,hr,List.countP_cons_of_pos (by simpa using haBad)]
      have hh : l.length=p.length+t.length+1 := by
        rw [← hl,List.length_append,hr,List.length_cons]
        omega
      rw [hcL,← hN,hh,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
      nlinarith only [hε]

end NHBandPoisson
