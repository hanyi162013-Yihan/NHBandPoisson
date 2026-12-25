module

public import PeriodicBands.VariableBlockCoordinates
public import PeriodicBands.ComplexVariableFlatBlockAlgebra

/-! # Exact assembly of a prescribed physical weight matrix and law pattern -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem complex_variable_diagonal_weights_zero_of_blocks {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) (η : Matrix ι ι ℂ)
    (hZero : ∀ k : ℕ, ∀ hk : k < r, ∀ i j : Fin (v k),
      η (e (variableBlockInclusion v r k hk i)) (e (variableBlockInclusion v r k hk j)) = 0) :
    ComplexVariableDiagonalWeightsZero v η r e := by
  induction r with
  | zero => trivial
  | succ r ih =>
      refine ⟨ih (Function.Embedding.inl.trans e) ?_, ?_⟩
      · intro k hk i j
        have h := hZero k (by omega) i j
        rw [variableBlockInclusion_earlier v r k hk, variableBlockInclusion_earlier v r k hk] at h
        exact h
      · intro i j
        have h := hZero r (by omega) i j
        rw [variableBlockInclusion_last, variableBlockInclusion_last] at h
        exact h

theorem complex_variable_flat_weights_eq_of_blocks {ι : Type*} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ↪ ι) (K η : Matrix ι ι ℂ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ)
    (hDiag : ∀ k : ℕ, ∀ hk : k < r, ∀ i j : Fin (v k), θ k i j =
      K (e (variableBlockInclusion v r k hk i)) (e (variableBlockInclusion v r k hk j)))
    (hCross : ∀ i j : VariableBlockIndex v r, variableBlockNumber v r i ≠ variableBlockNumber v r j →
      η (e i) (e j) = K (e i) (e j)) :
    complexVariableFlatWeights v θ η r e = K.submatrix e e := by
  induction r with
  | zero => ext i j; exact Fin.elim0 i
  | succ r ih =>
      have hChild : complexVariableFlatWeights v θ η r (Function.Embedding.inl.trans e) =
          K.submatrix (Function.Embedding.inl.trans e) (Function.Embedding.inl.trans e) := by
        apply ih
        · intro k hk i j
          have h := hDiag k (by omega) i j
          rw [variableBlockInclusion_earlier v r k hk, variableBlockInclusion_earlier v r k hk] at h
          exact h
        · intro i j hij
          exact hCross (Sum.inl i) (Sum.inl j) hij
      ext i j
      cases i with
      | inl i =>
          cases j with
          | inl j => exact congrArg (fun A => A i j) hChild
          | inr j =>
              exact hCross (Sum.inl i) (Sum.inr j) (by
                change variableBlockNumber v r i ≠ r
                exact Nat.ne_of_lt (variableBlockNumber_lt v r i))
      | inr i =>
          cases j with
          | inl j =>
              exact hCross (Sum.inr i) (Sum.inl j) (by
                change r ≠ variableBlockNumber v r j
                exact (Nat.ne_of_lt (variableBlockNumber_lt v r j)).symm)
          | inr j =>
              have h := hDiag r (by omega) i j
              rw [variableBlockInclusion_last, variableBlockInclusion_last] at h
              exact h

theorem complex_variable_flat_entry_law_eq_of_blocks {F ι : Type*} (laws : F → CenteredUnitLaw)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ↪ ι) (τ : ι → ι → F)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (hDiag : ∀ k : ℕ, ∀ hk : k < r, ∀ i j : Fin (v k), tags k i j =
      τ (e (variableBlockInclusion v r k hk i)) (e (variableBlockInclusion v r k hk j)))
    (i j : VariableBlockIndex v r) :
    complexVariableFlatEntryLaw laws (fun a b => laws (τ a b)) v tags r e i j = laws (τ (e i) (e j)) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
      have hChild : ∀ i j : VariableBlockIndex v r,
          complexVariableFlatEntryLaw laws (fun a b => laws (τ a b)) v tags r (Function.Embedding.inl.trans e) i j =
            laws (τ (e (Sum.inl i)) (e (Sum.inl j))) := by
        apply ih
        intro k hk i j
        have h := hDiag k (by omega) i j
        rw [variableBlockInclusion_earlier v r k hk, variableBlockInclusion_earlier v r k hk] at h
        exact h
      cases i with
      | inl i =>
          cases j with
          | inl j => exact hChild i j
          | inr j => exact complexVariableFlatEntryLaw_succ_inl_inr laws _ v tags r e i j
      | inr i =>
          cases j with
          | inl j =>
              exact complexVariableSourceEntryLaw_outside laws _ v tags r _
          | inr j =>
              rw [complexVariableFlatEntryLaw_succ_inr_inr]
              have h := hDiag r (by omega) i j
              rw [variableBlockInclusion_last, variableBlockInclusion_last] at h
              rw [h]

end PeriodicBands
