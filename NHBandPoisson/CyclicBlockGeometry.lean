module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Cyclic distances and short intervals of blocks. -/

@[expose] public section

open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {ℓ : ℕ} [NeZero ℓ]

/-- The shortest circular distance between two blocks. -/
def cyclicBlockDistance (i j : Fin ℓ) : ℕ :=
  ((ZMod.finEquiv ℓ) (j - i)).valMinAbs.natAbs

theorem cyclicBlockDistance_le_half (i j : Fin ℓ) : cyclicBlockDistance i j ≤ ℓ / 2 :=
  ZMod.natAbs_valMinAbs_le _

theorem cyclicBlockDistance_self (i : Fin ℓ) : cyclicBlockDistance i i = 0 := by
  simp [cyclicBlockDistance, ZMod.valMinAbs_zero]

theorem cyclicBlockDistance_comm (i j : Fin ℓ) : cyclicBlockDistance i j = cyclicBlockDistance j i := by
  unfold cyclicBlockDistance
  rw [show i - j = -(j - i) by abel, map_neg, ZMod.natAbs_valMinAbs_neg]

theorem cyclicBlockDistance_triangle (i j k : Fin ℓ) :
    cyclicBlockDistance i k ≤ cyclicBlockDistance i j + cyclicBlockDistance j k := by
  unfold cyclicBlockDistance
  rw [show k - i = (j - i) + (k - j) by abel, map_add]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- An integer shift is at least as long as the shortest cyclic distance. -/
theorem cyclicBlockDistance_le_natAbs_of_shift (i j : Fin ℓ) (t : ℤ) (ht : i + (t : Fin ℓ) = j) :
    cyclicBlockDistance i j ≤ t.natAbs := by
  let x := (ZMod.finEquiv ℓ) (j - i)
  have hCast : (x.valMinAbs : ZMod ℓ) = (t : ZMod ℓ) := by
    rw [ZMod.coe_valMinAbs]
    unfold x
    rw [← ht, add_comm i, add_sub_cancel_right, map_intCast]
  exact ZMod.natAbs_min_of_le_div_two ℓ _ _ hCast (ZMod.natAbs_valMinAbs_le x)

theorem cyclicBlockDistance_finRotate_le (i : Fin ℓ) : cyclicBlockDistance i (finRotate ℓ i) ≤ 1 := by
  have h : i + ((1 : ℤ) : Fin ℓ) = finRotate ℓ i := by simp [finRotate_apply]
  exact cyclicBlockDistance_le_natAbs_of_shift i _ 1 h

theorem abs_cyclicBlockDistance_finRotate_sub_le (c i : Fin ℓ) :
    |(cyclicBlockDistance c (finRotate ℓ i) : ℝ) - (cyclicBlockDistance c i : ℝ)| ≤ 1 := by
  have h₁ := cyclicBlockDistance_triangle c i (finRotate ℓ i)
  have h₂ := cyclicBlockDistance_triangle c (finRotate ℓ i) i
  have h := cyclicBlockDistance_finRotate_le i
  rw [cyclicBlockDistance_comm (finRotate ℓ i) i] at h₂
  have h₁' : (cyclicBlockDistance c (finRotate ℓ i) : ℝ) ≤ (cyclicBlockDistance c i : ℝ) + 1 := by
    exact_mod_cast h₁.trans (Nat.add_le_add_left h _)
  have h₂' : (cyclicBlockDistance c i : ℝ) ≤ (cyclicBlockDistance c (finRotate ℓ i) : ℝ) + 1 := by
    exact_mod_cast h₂.trans (Nat.add_le_add_left h _)
  exact abs_le.mpr ⟨by linarith only [h₂'], by linarith only [h₁']⟩

/-- The cyclic interval of integer shifts from `-r` to `r`. -/
def cyclicBlockBall (i : Fin ℓ) (r : ℕ) : Finset (Fin ℓ) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).image (fun t : ℤ ↦ i + (t : Fin ℓ))

theorem mem_cyclicBlockBall {i j : Fin ℓ} {r : ℕ} :
    j ∈ cyclicBlockBall i r ↔ cyclicBlockDistance i j ≤ r := by
  constructor
  · intro h
    obtain ⟨t, ht, hj⟩ := Finset.mem_image.mp h
    have htr := Finset.mem_Icc.mp ht
    have habs : t.natAbs ≤ r := by omega
    exact (cyclicBlockDistance_le_natAbs_of_shift i j t hj).trans habs
  · intro h
    let e := ZMod.finEquiv ℓ
    let t := (e (j - i)).valMinAbs
    have ht : t.natAbs ≤ r := h
    have he : i + (t : Fin ℓ) = j := by
      apply e.injective
      rw [map_add, map_intCast, show (t : ZMod ℓ) = e (j - i) from ZMod.coe_valMinAbs _,
        map_sub, add_comm, sub_add_cancel]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr (by omega), he⟩

theorem card_cyclicBlockBall_le (i : Fin ℓ) (r : ℕ) : (cyclicBlockBall i r).card ≤ 2 * r + 1 := by
  unfold cyclicBlockBall
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

theorem card_cyclicBlockBall_ge (i : Fin ℓ) {r : ℕ} (hr : r < ℓ) :
    r + 1 ≤ (cyclicBlockBall i r).card := by
  let f (j : Fin (r + 1)) := i + (j.val : Fin ℓ)
  have hf : Function.Injective f := by
    intro j k h
    have h' : (j.val : Fin ℓ) = (k.val : Fin ℓ) := add_left_cancel h
    apply Fin.ext
    have hv := congrArg Fin.val h'
    rw [Fin.val_cast_of_lt (j.isLt.trans_le (by omega)), Fin.val_cast_of_lt (k.isLt.trans_le (by omega))] at hv
    exact hv
  have h : Finset.univ.image f ⊆ cyclicBlockBall i r := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    apply mem_cyclicBlockBall.mpr
    have h' : i + ((a.val : ℤ) : Fin ℓ) = f a := by simp [f]
    exact (cyclicBlockDistance_le_natAbs_of_shift i (f a) (a.val : ℤ) h').trans (by simpa using a.isLt)
  have H := Finset.card_le_card h
  rwa [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at H

end NHBandPoisson
