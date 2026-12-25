module

public import PeriodicBands.VariableFlatBlockAlgebra

/-! # Physical coordinates of the individual unequal coarse blocks -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

def variableBlockInclusion (v : ℕ → ℕ) :
    (r k : ℕ) → k < r → Fin (v k) ↪ VariableBlockIndex v r
  | 0, _, h => by omega
  | r + 1, k, h =>
      if hk : k < r then (variableBlockInclusion v r k hk).trans Function.Embedding.inl
      else (finCongr (congrArg v (show k = r by omega))).toEmbedding.trans Function.Embedding.inr

theorem variableBlockInclusion_earlier (v : ℕ → ℕ) (r k : ℕ) (hk : k < r) (i : Fin (v k)) :
    variableBlockInclusion v (r + 1) k (by omega) i = Sum.inl (variableBlockInclusion v r k hk i) := by
  simp only [variableBlockInclusion, dif_pos hk, Function.Embedding.trans_apply,
    Function.Embedding.inl_apply]
  rfl

theorem variableBlockInclusion_last (v : ℕ → ℕ) (r : ℕ) (i : Fin (v r)) :
    variableBlockInclusion v (r + 1) r (by omega) i = Sum.inr i := by
  simp only [variableBlockInclusion, dif_neg (Nat.lt_irrefl r), Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, Equiv.toEmbedding_apply]
  rfl

def variableBlockNumber (v : ℕ → ℕ) : (r : ℕ) → VariableBlockIndex v r → ℕ
  | 0, i => Fin.elim0 i
  | r + 1, Sum.inl i => variableBlockNumber v r i
  | r + 1, Sum.inr _ => r

theorem variableBlockNumber_lt (v : ℕ → ℕ) (r : ℕ) (i : VariableBlockIndex v r) :
    variableBlockNumber v r i < r := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
      cases i with
      | inl i => exact (ih i).trans (Nat.lt_succ_self r)
      | inr i => exact Nat.lt_succ_self r

theorem variableBlockNumber_inclusion (v : ℕ → ℕ) (r k : ℕ) (hk : k < r) (i : Fin (v k)) :
    variableBlockNumber v r (variableBlockInclusion v r k hk i) = k := by
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases hkr : k < r
      · rw [variableBlockInclusion_earlier v r k hkr]
        exact ih hkr
      · have hEq : k = r := by omega
        subst k
        rw [variableBlockInclusion_last]
        rfl

theorem variableBlockInclusion_exhausts (v : ℕ → ℕ) (r : ℕ) (i : VariableBlockIndex v r) :
    ∃ k : ℕ, ∃ hk : k < r, ∃ j : Fin (v k), variableBlockInclusion v r k hk j = i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
      cases i with
      | inl i =>
          obtain ⟨k, hk, j, hj⟩ := ih i
          refine ⟨k, by omega, j, ?_⟩
          rw [variableBlockInclusion_earlier v r k hk, hj]
      | inr i => exact ⟨r, Nat.lt_succ_self r, i, variableBlockInclusion_last v r i⟩

def variableDiagonalData {α : Type*} (v : ℕ → ℕ) (r : ℕ)
    (A : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) α) (a : α)
    (k : ℕ) (i j : Fin (v k)) : α :=
  if hk : k < r then A (variableBlockInclusion v r k hk i) (variableBlockInclusion v r k hk j) else a

theorem variableDiagonalData_apply {α : Type*} (v : ℕ → ℕ) (r k : ℕ) (hk : k < r)
    (A : Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) α) (a : α) (i j : Fin (v k)) :
    variableDiagonalData v r A a k i j =
      A (variableBlockInclusion v r k hk i) (variableBlockInclusion v r k hk j) := by
  simp only [variableDiagonalData, dif_pos hk]

end PeriodicBands
