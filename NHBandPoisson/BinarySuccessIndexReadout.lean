module

public import NHBandPoisson.BernoulliSuccessGaps

/-! A monotone enumeration of occupied indices recovers the
successive failure counts whenever its initial indices are distinct. -/

@[expose] public section

noncomputable section

open Function Filter Set
open scoped Classical

namespace NHBandPoisson

def binaryConsumed (u : ℕ → Bool) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (binarySuccessGaps u j + 1)

theorem binaryConsumed_succ (u : ℕ → Bool) (k : ℕ) :
    binaryConsumed u (k + 1) = binaryConsumed u k + (binarySuccessGaps u k + 1) := by
  unfold binaryConsumed
  rw [Finset.sum_range_succ]

theorem iterate_binaryAfterFirstSuccess_eq_shift (u : ℕ → Bool) (k j : ℕ) :
    (binaryAfterFirstSuccess^[k]) u j = u (binaryConsumed u k + j) := by
  induction k generalizing j with
  | zero => simp [binaryConsumed]
  | succ k ih =>
      rw [Function.iterate_succ_apply', binaryAfterFirstSuccess, ih, binaryConsumed_succ]
      change u (binaryConsumed u k + (binarySuccessGaps u k + 1 + j)) =
        u (binaryConsumed u k + (binarySuccessGaps u k + 1) + j)
      simp only [Nat.add_assoc]

theorem binaryFirstSuccess_eq_of_true_and_no_earlier {u : ℕ → Bool} {n : ℕ}
    (hTrue : u n = true) (hPrev : ∀ j < n, u j ≠ true) : binaryFirstSuccess u = n := by
  have hu : u ∈ binaryHasSuccess := ⟨n, hTrue⟩
  rw [binaryFirstSuccess, dite_eq_left hu]
  apply le_antisymm (Nat.find_min' hu hTrue)
  exact le_of_not_gt (fun h ↦ hPrev _ h (Nat.find_spec hu))

theorem binaryConsumed_succ_eq_of_increasing_indices (u : ℕ → Bool) (J : ℕ → ℕ)
    (hJ : Monotone J) (hOcc : ∀ n, u n = true ↔ ∃ j, J j = n) (k : ℕ)
    (hStrict : ∀ j < k, J j < J (j + 1)) :
    binaryConsumed u (k + 1) = J k + 1 := by
  induction k with
  | zero =>
      have hFirst : binaryFirstSuccess u = J 0 := by
        apply binaryFirstSuccess_eq_of_true_and_no_earlier ((hOcc _).mpr ⟨0, rfl⟩)
        intro n hn hU
        obtain ⟨j, hj⟩ := (hOcc n).mp hU
        have h := hJ (Nat.zero_le j)
        omega
      rw [binaryConsumed_succ]
      simp [binaryConsumed, binarySuccessGaps, hFirst]
  | succ k ih =>
      have hC : binaryConsumed u (k + 1) = J k + 1 :=
        ih (fun j hj ↦ hStrict j (hj.trans (Nat.lt_succ_self k)))
      let m := binaryConsumed u (k + 1)
      have hM : m ≤ J (k + 1) := by
        change binaryConsumed u (k + 1) ≤ J (k + 1)
        rw [hC]
        exact hStrict k (Nat.lt_succ_self k)
      have hGap : binarySuccessGaps u (k + 1) = J (k + 1) - m := by
        apply binaryFirstSuccess_eq_of_true_and_no_earlier
        · rw [iterate_binaryAfterFirstSuccess_eq_shift]
          have he : m + (J (k + 1) - m) = J (k + 1) := Nat.add_sub_of_le hM
          change u (m + (J (k + 1) - m)) = true
          rw [he]
          exact (hOcc _).mpr ⟨k + 1, rfl⟩
        · intro j hj
          rw [iterate_binaryAfterFirstSuccess_eq_shift]
          intro h
          obtain ⟨i, hi⟩ := (hOcc (m + j)).mp h
          have hiK : i ≤ k := by
            by_contra! hi'
            have h : J (k + 1) ≤ J i := hJ (Nat.succ_le_of_lt hi')
            have hj' : m + j < J (k + 1) := by omega
            exact hj'.not_ge (hi ▸ h)
          have h := hJ hiK
          change m = J k + 1 at hC
          omega
      rw [binaryConsumed_succ]
      change m + (binarySuccessGaps u (k + 1) + 1) = J (k + 1) + 1
      rw [hGap]
      omega

theorem binarySuccessGaps_zero_eq_of_indices (u : ℕ → Bool) (J : ℕ → ℕ)
    (hJ : Monotone J) (hOcc : ∀ n, u n = true ↔ ∃ j, J j = n) :
    binarySuccessGaps u 0 = J 0 := by
  have h := binaryConsumed_succ_eq_of_increasing_indices u J hJ hOcc 0 (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
  rw [binaryConsumed_succ] at h
  simp [binaryConsumed] at h
  exact h

theorem binarySuccessGaps_succ_eq_of_indices (u : ℕ → Bool) (J : ℕ → ℕ)
    (hJ : Monotone J) (hOcc : ∀ n, u n = true ↔ ∃ j, J j = n) (k : ℕ)
    (hStrict : ∀ j < k + 1, J j < J (j + 1)) :
    binarySuccessGaps u (k + 1) = J (k + 1) - J k - 1 := by
  have h₁ := binaryConsumed_succ_eq_of_increasing_indices u J hJ hOcc (k + 1) hStrict
  have h₀ := binaryConsumed_succ_eq_of_increasing_indices u J hJ hOcc k
    (fun j hj ↦ hStrict j (hj.trans (Nat.lt_succ_self k)))
  rw [binaryConsumed_succ] at h₁
  omega

end NHBandPoisson
