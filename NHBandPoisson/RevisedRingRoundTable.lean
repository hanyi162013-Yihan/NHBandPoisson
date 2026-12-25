module

public import NHBandPoisson.RevisedRingEdgeCost

/-! Restore the diagonal by the row constraints. Conservation of the
current restores the column constraints at the same time. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} {δ D q : ℝ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical S : Finset (Fin n)} {x : Config W n}

def rounded (P : Fin n → Fin n → Prop) [DecidableRel P]
    (S : Finset (Fin n)) (q : ℝ) (x : Config W n) : Config W n :=
  (fun i ↦ if i∈S then ⟨⌊(W:ℝ)*q⌋₊ % W,Nat.mod_lt _ (Fin.pos (x.1 i))⟩ else x.1 i,
   fun i j ↦ if i=j ∧ i∈S then
      W-⌊(W:ℝ)*q⌋₊ - (roundEdge P S q x i (i-1) + roundEdge P S q x i (i+1))
    else roundEdge P S q x i j)

theorem rounded_outside {i : Fin n} (hi : i∉S) :
    (rounded P S q x).1 i = x.1 i ∧ (rounded P S q x).2 i = x.2 i := by
  constructor
  · simp [rounded,hi]
  · funext j
    simp [rounded,roundEdge,hi]

theorem rounded_code {i : Fin n} (hi : i∉S) :
    encode x i = encode (rounded P S q x) i := by
  obtain ⟨hl,hB⟩ := rounded_outside (P:=P) (q:=q) (x:=x) hi
  simp [encode,row,hl,hB]

namespace RoundData

variable (h : RoundData P physical S δ D q x)
include h

theorem forced_floor {i : Fin n} (hi : i∈S) :
    ((rounded P S q x).1 i).val = ⌊(W:ℝ)*q⌋₊ := by
  have hw := h.scales.width
  have ht := h.scales.positive
  have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg W) h.scales.nonneg)
  have hs : (⌊(W:ℝ)*q⌋₊:ℝ)<W := by
    linarith only [hf,mul_le_mul_of_nonneg_left h.scales.bulk (Nat.cast_nonneg W),
      mul_pos (show 0<(W:ℝ) by positivity) ht]
  have hl : ⌊(W:ℝ)*q⌋₊ < W := by exact_mod_cast hs
  simp [rounded,hi,Nat.mod_eq_of_lt hl]

theorem supported (i j : Fin n) (hp : ¬P i j) : (rounded P S q x).2 i j = 0 := by
  have hne : i≠j := fun he ↦ hp (he ▸ h.shape.refl i)
  simp [rounded,roundEdge,hne,hp,(mem_carrier.mp h.feasible).2.2 i j hp]

theorem diag_space {i : Fin n} (hi : i∈S) :
    roundEdge P S q x i (i-1) + roundEdge P S q x i (i+1) < W-⌊(W:ℝ)*q⌋₊ := by
  have hL := (h.edge_estimate (j:=i-1) hi ((adjacent_iff_add_one _ _).mpr (by simp))).1
  have hR := (h.edge_estimate (j:=i+1) hi ((adjacent_iff_add_one _ _).mpr (by simp))).1
  have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg W) h.scales.nonneg)
  have he : 3*margin W q = W-W*q := by unfold margin; ring
  have ht : (roundEdge P S q x i (i-1):ℝ) + roundEdge P S q x i (i+1) +
      ⌊(W:ℝ)*q⌋₊ < W := by linarith only [hL,hR,hf,he,h.scales.big]
  exact Nat.lt_sub_iff_add_lt.mpr (by exact_mod_cast ht)

theorem make_row (i : Fin n) :
    ∑ j,(rounded P S q x).2 i j = capacity (rounded P S q x).1 i := by
  by_cases hi : i∈S
  · have hne : (1:Fin n)≠0 := by
      intro he
      have h' := congrArg Fin.val he
      rw [Fin.val_one',Nat.mod_eq_of_lt (by have := h.shape.size; omega),Fin.val_zero] at h'
      omega
    have hL : i≠i-1 := fun he ↦ hne (sub_eq_self.mp he.symm)
    have hR : i≠i+1 := fun he ↦ hne (add_eq_left.mp he.symm)
    rw [nominal_sum h.shape.size i _ (fun j hj ↦ h.supported i j (mt h.shape.localize hj)),
      capacity,h.forced_floor hi]
    simp only [rounded,hL,hR,false_and,ite_false,hi,and_self,ite_true]
    have := h.diag_space hi
    omega
  · rw [(rounded_outside hi).2,capacity,(rounded_outside hi).1]
    exact (mem_carrier.mp h.feasible).1 i

theorem make_column (i : Fin n) :
    ∑ j,(rounded P S q x).2 j i = capacity (rounded P S q x).1 i := by
  have he (j) : (rounded P S q x).2 i j + (if S=univ then 0 else x.2 j i) =
      (rounded P S q x).2 j i + (if S=univ then 0 else x.2 i j) := by
    by_cases hij : i=j
    · subst j; rfl
    · simp only [rounded,hij,Ne.symm hij,false_and,ite_false]
      exact roundEdge_balanced h.shape h.feasible i j
  have hs := sum_congr (rfl : univ=univ) (fun j _ ↦ he j)
  rw [sum_add_distrib,sum_add_distrib,h.make_row] at hs
  by_cases hu : S=univ
  · simpa only [ite_eq_left hu,sum_const_zero,add_zero] using hs.symm
  · simp only [ite_eq_right hu,(mem_carrier.mp h.feasible).1 i,
      (mem_carrier.mp h.feasible).2.1 i] at hs
    exact Nat.add_right_cancel hs.symm

theorem rounded_mem : rounded P S q x ∈ carrier P W :=
  mem_carrier.mpr ⟨h.make_row,h.make_column,h.supported⟩

theorem preserve_pos {i j : Fin n} (hij : P i j) (hp : 0<x.2 i j) :
    0 < (rounded P S q x).2 i j := by
  by_cases hi : i∈S
  · by_cases hj : j∈S
    · by_cases he : i=j
      · subst j
        simp only [rounded,hi,and_self,ite_true]
        exact Nat.sub_pos_of_lt (h.diag_space hi)
      · simp only [rounded,he,false_and,ite_false]
        exact h.internal_pos hi hj hij
    · have he : i≠j := by rintro rfl; contradiction
      simpa [rounded,roundEdge,hj,he] using hp
  · rw [(rounded_outside hi).2]
    exact hp

end RoundData
end NHBandPoisson.RevisedRing
