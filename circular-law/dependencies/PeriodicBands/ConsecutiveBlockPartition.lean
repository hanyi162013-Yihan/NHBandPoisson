module

public import PeriodicBands.VariableBlockCoordinates

/-! # A fixed number of consecutive, almost equal blocks

For N <= r*W, all blocks have width <= W. For N >= r, their
aspect ratio is at most 2*r. Keeping r fixed avoids a varying-block-count
subsequence argument in fixed-aspect convergence.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

def consecutiveBlockEquiv (v : ℕ → ℕ) : (r : ℕ) → VariableBlockIndex v r ≃ Fin (variableBlockDimension v r)
  | 0 => Equiv.refl _
  | r + 1 => ((consecutiveBlockEquiv v r).sumCongr (Equiv.refl (Fin (v r)))).trans finSumFinEquiv

theorem consecutiveBlockEquiv_inclusion_val (v : ℕ → ℕ) (r k : ℕ) (hk : k < r) (i : Fin (v k)) :
    (consecutiveBlockEquiv v r (variableBlockInclusion v r k hk i)).val = variableBlockDimension v k + i.val := by
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases hkr : k < r
      · rw [variableBlockInclusion_earlier v r k hkr]
        simpa only [consecutiveBlockEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
          finSumFinEquiv_apply_left, Fin.val_castAdd] using! ih hkr
      · have hEq : k = r := by omega
        subst k
        rw [variableBlockInclusion_last]
        change (finSumFinEquiv (Sum.inr i) : Fin (variableBlockDimension v r + v r)).val = _
        rw [finSumFinEquiv_apply_right]
        rfl

def consecutiveBlockEquivFin (v : ℕ → ℕ) (r N : ℕ) (hDim : variableBlockDimension v r = N) :
    VariableBlockIndex v r ≃ Fin N :=
  (consecutiveBlockEquiv v r).trans (finCongr hDim)

theorem consecutiveBlockEquivFin_inclusion_val (v : ℕ → ℕ) (r N : ℕ)
    (hDim : variableBlockDimension v r = N) (k : ℕ) (hk : k < r) (i : Fin (v k)) :
    (consecutiveBlockEquivFin v r N hDim (variableBlockInclusion v r k hk i)).val =
      variableBlockDimension v k + i.val := by
  exact consecutiveBlockEquiv_inclusion_val v r k hk i

theorem consecutive_block_internal_distance {N : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (hDim : variableBlockDimension v r = N) (k : ℕ) (hk : k < r) (i j : Fin (v k)) :
    Nat.dist (consecutiveBlockEquivFin v r N hDim (variableBlockInclusion v r k hk i)).val
      (consecutiveBlockEquivFin v r N hDim (variableBlockInclusion v r k hk j)).val < v k := by
  rw [consecutiveBlockEquivFin_inclusion_val, consecutiveBlockEquivFin_inclusion_val]
  have hi := i.isLt
  have hj := j.isLt
  rcases le_total i.val j.val with hij | hji
  · rw [Nat.dist_eq_sub_of_le (Nat.add_le_add_left hij _)]
    omega
  · rw [Nat.dist_eq_sub_of_le_right (Nat.add_le_add_left hji _)]
    omega

def balancedBlockWidth (N r k : ℕ) : ℕ := N / r + if k < N % r then 1 else 0

theorem balancedBlockDimension (N r t : ℕ) :
    variableBlockDimension (balancedBlockWidth N r) t = t * (N / r) + min t (N % r) := by
  induction t with
  | zero => simp only [variableBlockDimension, Nat.zero_mul, Nat.zero_min, Nat.add_zero]
  | succ t ih =>
      rw [variableBlockDimension, ih]
      by_cases ht : t < N % r
      · simp only [balancedBlockWidth, if_pos ht, min_eq_left ht.le,
          min_eq_left (show t + 1 ≤ N % r by omega), Nat.succ_mul]
        omega
      · simp only [balancedBlockWidth, if_neg ht, min_eq_right (show N % r ≤ t by omega),
          min_eq_right (show N % r ≤ t + 1 by omega), Nat.succ_mul]
        omega

theorem balancedBlockDimension_eq (N r : ℕ) (hr : 0 < r) :
    variableBlockDimension (balancedBlockWidth N r) r = N := by
  rw [balancedBlockDimension, min_eq_right (Nat.mod_lt N hr).le]
  have hDiv := Nat.mod_add_div N r
  omega

theorem balancedBlockWidth_ge_quotient (N r k : ℕ) : N / r ≤ balancedBlockWidth N r k := by
  unfold balancedBlockWidth
  omega

theorem balancedBlockWidth_pos {N r : ℕ} (hr : 0 < r) (hN : r ≤ N) (k : ℕ) :
    0 < balancedBlockWidth N r k :=
  (Nat.div_pos hN hr).trans_le (balancedBlockWidth_ge_quotient N r k)

theorem balancedBlockWidth_le_band {N r W : ℕ} (hr : 0 < r) (hN : N ≤ r * W) (k : ℕ) :
    balancedBlockWidth N r k ≤ W := by
  have hDiv := Nat.mod_add_div N r
  have hMod := Nat.mod_lt N hr
  unfold balancedBlockWidth
  by_cases hk : k < N % r
  · rw [if_pos hk]
    by_contra h
    have hQ : W ≤ N / r := by omega
    have hMul := Nat.mul_le_mul_left r hQ
    omega
  · rw [if_neg hk]
    by_contra h
    have hQ : W + 1 ≤ N / r := by omega
    have hMul := Nat.mul_le_mul_left r hQ
    rw [Nat.mul_add, Nat.mul_one] at hMul
    omega

theorem balancedBlockWidth_aspect {N r : ℕ} (hr : 0 < r) (hN : r ≤ N) (k : ℕ) :
    N ≤ (2 * r) * balancedBlockWidth N r k := by
  have hDiv := Nat.mod_add_div N r
  have hMod := Nat.mod_lt N hr
  have hQ := Nat.div_pos hN hr
  have hRQ : r ≤ r * (N / r) := Nat.le_mul_of_pos_right r hQ
  calc
    N = r * (N / r) + N % r := by omega
    _ ≤ r * (N / r) + r * (N / r) := by omega
    _ = (2 * r) * (N / r) := by ring
    _ ≤ (2 * r) * balancedBlockWidth N r k :=
      Nat.mul_le_mul_left _ (balancedBlockWidth_ge_quotient N r k)

end PeriodicBands
