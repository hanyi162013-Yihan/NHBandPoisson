module

public import PeriodicBands.FractionalCutSuppression
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Actual directed crossing labels in separated periodic-band cuts

The cut in cell `c` is between rows `c*(2W+1)+W-1` and
`c*(2W+1)+W`. Both orientations of each crossing edge are counted.
The unused final row of each cell separates the source-row windows.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

abbrev CrossingSlot (W : ℕ) := (r : Fin W) × Fin (r.val + 1)

abbrev DirectedCrossing (W : ℕ) := Bool × CrossingSlot W

theorem directedCrossing_card (W : ℕ) : Fintype.card (DirectedCrossing W) = crossingLabelCount W := by
  have hsum : ∀ n : ℕ, 2 * (∑ r : Fin n, (r.val + 1)) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith
  simpa [DirectedCrossing, CrossingSlot, Fintype.card_sigma, crossingLabelCount] using hsum W

def crossingLeft (W : ℕ) (p : CrossingSlot W) : ℕ := W - 1 - p.2.val

def crossingRight (W : ℕ) (p : CrossingSlot W) : ℕ := W + p.1.val - p.2.val

theorem crossing_endpoints {W : ℕ} (p : CrossingSlot W) :
    crossingLeft W p < W ∧ W ≤ crossingRight W p ∧ crossingRight W p < 2 * W ∧
      crossingRight W p - crossingLeft W p = p.1.val + 1 := by
  have hr := p.1.isLt
  have ha := p.2.isLt
  dsimp [crossingLeft, crossingRight]
  omega

def crossingSource (W : ℕ) (d : DirectedCrossing W) : ℕ :=
  if d.1 then crossingRight W d.2 else crossingLeft W d.2

def crossingTarget (W : ℕ) (d : DirectedCrossing W) : ℕ :=
  if d.1 then crossingLeft W d.2 else crossingRight W d.2

theorem crossing_source_lt {W : ℕ} (d : DirectedCrossing W) : crossingSource W d < 2 * W + 1 := by
  have h := crossing_endpoints d.2
  dsimp only [crossingSource]
  split_ifs <;> omega

theorem crossing_target_lt {W : ℕ} (d : DirectedCrossing W) : crossingTarget W d < 2 * W + 1 := by
  have h := crossing_endpoints d.2
  dsimp only [crossingTarget]
  split_ifs <;> omega

theorem crossing_endpoints_injective (W : ℕ) :
    Function.Injective (fun d : DirectedCrossing W => (crossingSource W d, crossingTarget W d)) := by
  rintro ⟨b, r, a⟩ ⟨b', r', a'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hr := r.isLt
  have ha := a.isLt
  have hr' := r'.isLt
  have ha' := a'.isLt
  cases b <;> cases b' <;> simp only [crossingSource, crossingTarget, Bool.false_eq_true,
    ite_false, ite_true, crossingLeft, crossingRight] at h1 h2
  all_goals try omega
  all_goals
    have heq : r = r' := Fin.ext (by omega)
    subst r'
    have heq' : a = a' := Fin.ext (by omega)
    subst a'
    rfl

def cutPosition (W : ℕ) {M : ℕ} (c : Fin M) : ℕ := c.val * (2 * W + 1) + W

def cutRow {M W : ℕ} (c : Fin M) (r : ℕ) (hr : r < 2 * W + 1) : Fin ((2 * W + 1) * M) :=
  ⟨c.val * (2 * W + 1) + r, by
    have h := Nat.mul_le_mul_right (2 * W + 1) (Nat.succ_le_of_lt c.isLt)
    rw [Nat.mul_comm M] at h
    nlinarith⟩

def cutLabel {M W : ℕ} (c : Fin M) (d : DirectedCrossing W) :
    Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M) :=
  (cutRow c (crossingSource W d) (crossing_source_lt d),
    cutRow c (crossingTarget W d) (crossing_target_lt d))

theorem cutRow_cell {M W : ℕ} (c : Fin M) (r : ℕ) (hr : r < 2 * W + 1) :
    (cutRow c r hr).val / (2 * W + 1) = c.val := by
  change (c.val * (2 * W + 1) + r) / (2 * W + 1) = c.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (show 0 < 2 * W + 1 by omega), Nat.div_eq_of_lt hr, zero_add]

theorem cutLabel_injective (M W : ℕ) :
    Function.Injective (fun p : Fin M × DirectedCrossing W => cutLabel p.1 p.2) := by
  rintro ⟨c, d⟩ ⟨c', d'⟩ h
  have hrow := congrArg (fun e => (e.1 : Fin ((2 * W + 1) * M)).val / (2 * W + 1)) h
  simp only [cutLabel, cutRow_cell] at hrow
  have hc : c = c' := Fin.ext hrow
  subst c'
  have h1 := congrArg (fun e => (e.1 : Fin ((2 * W + 1) * M)).val) h
  have h2 := congrArg (fun e => (e.2 : Fin ((2 * W + 1) * M)).val) h
  simp only [cutLabel, cutRow] at h1 h2
  have hd : d = d' := crossing_endpoints_injective W (Prod.ext (Nat.add_left_cancel h1) (Nat.add_left_cancel h2))
  subst d'
  rfl

def CrossesInteriorCut {N : ℕ} (W c : ℕ) (e : Fin N × Fin N) : Prop :=
  (e.1.val < c ∧ c ≤ e.2.val ∧ e.2.val - e.1.val ≤ W) ∨
    (e.2.val < c ∧ c ≤ e.1.val ∧ e.1.val - e.2.val ≤ W)

theorem cutLabel_crosses {M W : ℕ} (c : Fin M) (d : DirectedCrossing W) :
    CrossesInteriorCut W (cutPosition W c) (cutLabel c d) := by
  have h := crossing_endpoints d.2
  have hr := d.2.1.isLt
  cases hd : d.1 <;>
    simp only [CrossesInteriorCut, cutPosition, cutLabel, cutRow, crossingSource,
      crossingTarget, hd, Bool.false_eq_true, ite_false, ite_true]
  · left; omega
  · right; omega

theorem cutLabel_exhausts_crossings {M W : ℕ} (c : Fin M)
    (e : Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M)) :
    CrossesInteriorCut W (cutPosition W c) e ↔ ∃ d : DirectedCrossing W, cutLabel c d = e := by
  constructor
  · intro h
    have hBuild (i j : Fin ((2 * W + 1) * M))
        (hi : i.val < cutPosition W c) (hj : cutPosition W c ≤ j.val)
        (hij : j.val - i.val ≤ W) :
        ∃ p : CrossingSlot W,
          c.val * (2 * W + 1) + crossingLeft W p = i.val ∧
          c.val * (2 * W + 1) + crossingRight W p = j.val := by
      dsimp only [cutPosition] at hi hj
      let r : Fin W := ⟨j.val - i.val - 1, by omega⟩
      let a : Fin (r.val + 1) := ⟨cutPosition W c - 1 - i.val, by dsimp [r, cutPosition] at *; omega⟩
      refine ⟨⟨r, a⟩, ?_⟩
      dsimp [crossingLeft, crossingRight, r, a, cutPosition] at *
      omega
    rcases h with ⟨hi, hj, hij⟩ | ⟨hj, hi, hji⟩
    · obtain ⟨p, hp, hp'⟩ := hBuild e.1 e.2 hi hj hij
      exact ⟨(false, p), Prod.ext (Fin.ext hp) (Fin.ext hp')⟩
    · obtain ⟨p, hp, hp'⟩ := hBuild e.2 e.1 hj hi hji
      exact ⟨(true, p), Prod.ext (Fin.ext hp') (Fin.ext hp)⟩
  · rintro ⟨d, rfl⟩
    exact cutLabel_crosses c d

theorem crossing_sets_pairwise_disjoint {M W : ℕ} {c c' : Fin M} (h : c ≠ c') :
    Disjoint {e : Fin ((2 * W + 1) * M) × Fin ((2 * W + 1) * M) |
      CrossesInteriorCut W (cutPosition W c) e}
      {e | CrossesInteriorCut W (cutPosition W c') e} := by
  apply Set.disjoint_left.mpr
  intro e he he'
  obtain ⟨d, hd⟩ := (cutLabel_exhausts_crossings c e).mp he
  obtain ⟨d', hd'⟩ := (cutLabel_exhausts_crossings c' e).mp he'
  have hc := cutLabel_injective M W (a₁ := (c, d)) (a₂ := (c', d')) (hd.trans hd'.symm)
  exact h (congrArg Prod.fst hc)

end PeriodicBands
