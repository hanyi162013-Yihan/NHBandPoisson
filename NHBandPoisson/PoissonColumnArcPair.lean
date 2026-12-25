module

public import NHBandPoisson.PoissonColumnArcInterval

/-! Section 6.2, after (6.9). For the periodic graph, propagate toward
each of the two blocks at distance r using the long arc between the
source and the other block. Each target window stays at distance at
least r−1 from both ends. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Fin.NatCast Fin.CommRing

namespace NHBandPoisson

private theorem poisson_arc_cyclic_offset {L n : ℕ} [NeZero L]
    (s : Fin L) (hn : n ≤ L) (k : Fin n) :
    (RevisedCoreArc.cyclic s hn).block k = (k.val : Fin L) + s := by
  rw [Fin.ext_iff, RevisedCoreArc.cyclic_val, Fin.val_add_eq_ite, Fin.val_natCast,
    Nat.mod_eq_of_lt (k.isLt.trans_le hn)]

theorem poisson_arc_pair {W L r : ℕ} [NeZero L] {w : ℂ} {ε B : ℝ}
    (hr : 1 ≤ r) (hr' : 3*r ≤ L)
    (h : ∀ n : ℕ, ∀ hn : 2 ≤ n, n ≤ L →
      PoissonIntervalBound W n hn (Adjacent (ℓ:=L)) w (r-1) ε B)
    (i : Site W L) :
    let M := fun a ↦ poissonArcMass Adjacent i a w
    let x := M i.1
    let u := M (i.1 - (r:Fin L))
    let v := M (i.1 + (r:Fin L))
    matrixLaw W L {X | ε * (x X + v X) < u X} ≤ ENNReal.ofReal (8*B*ε^3) ∧
    matrixLaw W L {X | ε * (x X + u X) < v X} ≤ ENNReal.ofReal (8*B*ε^3) := by
  let n := L-r+1
  have hn : 2 ≤ n := by omega
  have hn' : n ≤ L := by omega
  let A (s : Fin L) := RevisedCoreArc.cyclic s hn'
  let kLeft : Fin n := ⟨L-2*r,by omega⟩
  let kRight : Fin n := ⟨r,by omega⟩
  have hfirst (s) : (A s).block (revisedCoreEndBlock hn 0) = s := by
    unfold A
    rw [poisson_arc_cyclic_offset]
    change ((0:ℕ):Fin L) + s = s
    simp
  have hlast (s) : (A s).block (revisedCoreEndBlock hn 1) = s - (r:Fin L) := by
    unfold A
    rw [poisson_arc_cyclic_offset]
    change ((L-r:ℕ):Fin L) + s = s - (r:Fin L)
    rw [Nat.cast_sub (by omega : r ≤ L),Fin.natCast_self,zero_sub,add_comm,sub_eq_add_neg]
  have hneg : (A (i.1 + (r:Fin L))).block kLeft = i.1 - (r:Fin L) := by
    unfold A
    rw [poisson_arc_cyclic_offset]
    change ((L-2*r:ℕ):Fin L) + (i.1 + (r:Fin L)) = _
    rw [Nat.cast_sub (by omega : 2*r ≤ L),Fin.natCast_self,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hpos : (A i.1).block kRight = i.1 + (r:Fin L) := by
    unfold A
    rw [poisson_arc_cyclic_offset]
    exact add_comm _ _
  have hwin (k : Fin n) (h₁ : r ≤ k.val) (h₂ : k.val+r < n) :
      ∀ a ∈ revisedCoreBlocks k, r-1 ≤ a.val ∧ a.val+(r-1) < n := by
    intro a ha
    have ho := (Finset.mem_filter.mp ha).2
    unfold OpenAdjacent at ho
    omega
  have hout (s : Fin L) (t : Fin 2) (he : (A s).block (revisedCoreEndBlock hn t) = i.1) :
      i.1 ∉ poissonArcInterior (A s) := by
    rintro ⟨j,hj,he'⟩
    exact hj (((A s).block.injective (he.trans he'.symm)) ▸ revisedCoreEndBlock_end hn t)
  have hend := (hlast (i.1+(r:Fin L))).trans (add_sub_cancel_right _ _)
  have hu := h n hn hn' _ kLeft (hwin kLeft (by change r ≤ L-2*r; omega)
    (by change L-2*r+r < n; omega)) i (hout _ 1 hend)
  have hv := h n hn hn' _ kRight (hwin kRight le_rfl (by change r+r < n; omega)) i
    (hout _ 0 (hfirst _))
  unfold PoissonArcBound at hu hv
  dsimp only at hu hv
  rw [hfirst,hend,hneg] at hu
  simp_rw [show ∀ X, poissonArcMass Adjacent i (i.1 + (r:Fin L)) w X +
    poissonArcMass Adjacent i i.1 w X = poissonArcMass Adjacent i i.1 w X +
      poissonArcMass Adjacent i (i.1 + (r:Fin L)) w X from fun X ↦ add_comm _ _] at hu
  rw [hfirst,hlast,hpos] at hv
  exact ⟨hu,hv⟩

end NHBandPoisson
