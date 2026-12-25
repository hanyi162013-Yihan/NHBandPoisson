module

public import NHBandPoisson.GibbsScore

/-! Recover log-masses from any zero-sum cyclic increment vector. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- Construct site values from cyclic increments by summing from site zero. -/
def cyclicPrefixValues {A : Type*} [AddCommGroup A] {ℓ : ℕ} (y : Fin ℓ → A) (i : Fin ℓ) : A :=
  ∑ k ∈ Finset.range i.val, if hk : k < ℓ then y ⟨k, hk⟩ else 0

theorem cyclicPrefixValues_at_zero {A : Type*} [AddCommGroup A] {ℓ : ℕ}
    (y : Fin ℓ → A) (h : 0 < ℓ) : cyclicPrefixValues y ⟨0, h⟩ = 0 := by
  simp [cyclicPrefixValues]

/-- The cyclic differences of the prefix values recover every zero-sum input. -/
theorem cyclicPrefixValues_difference {A : Type*} [AddCommGroup A] {ℓ : ℕ}
    (y : Fin ℓ → A) (hy : ∑ j, y j = 0) (i : Fin ℓ) :
    cyclicPrefixValues y (finRotate ℓ i) - cyclicPrefixValues y i = y i := by
  let b (k : ℕ) := if hk : k < ℓ then y ⟨k, hk⟩ else 0
  let _ : NeZero ℓ := i.neZero
  have hval : (finRotate ℓ i).val = (i.val + 1) % ℓ := by
    rw [finRotate_apply, Fin.add_def]
    change (i.val + 1 % ℓ) % ℓ = (i.val + 1) % ℓ
    rw [Nat.add_mod_mod]
  have hcur : b i.val = y i := by simp only [b, dite_eq_left i.isLt]
  change (∑ k ∈ Finset.range (finRotate ℓ i).val, b k) -
    (∑ k ∈ Finset.range i.val, b k) = y i
  by_cases hi : i.val + 1 < ℓ
  · rw [hval, Nat.mod_eq_of_lt hi, Finset.sum_range_succ, hcur, add_sub_cancel_left]
  · have heq : i.val + 1 = ℓ := by omega
    have hsum : (∑ k ∈ Finset.range ℓ, b k) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have h (j : Fin ℓ) : b j.val = y j := by simp only [b, dite_eq_left j.isLt]
      simp_rw [h]
      exact hy
    have hh : (∑ k ∈ Finset.range i.val, b k) + y i = 0 := by
      rwa [← heq, Finset.sum_range_succ, hcur] at hsum
    rw [hval, heq, Nat.mod_self, Finset.range_zero, Finset.sum_empty, ← hh, add_sub_cancel_left]

/-- The cyclic difference map is onto the subspace of zero-sum increments. -/
theorem logMassIncrements_surjective_on_ring {ℓ : ℕ} (y : RingIncrements ℓ) :
    ∃ x : Fin ℓ → ℝ, logMassIncrements x = y.val :=
  ⟨cyclicPrefixValues y.val, funext (cyclicPrefixValues_difference y.val y.property)⟩

/-- The bonds preceding a given site in the natural cyclic listing. -/
def prefixBonds {ℓ : ℕ} (j : Fin ℓ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i ↦ i.val < j.val

/-- Prefix sums of increments equal the difference from the initial log-mass. -/
theorem sum_prefixBonds_logMassIncrements {ℓ : ℕ} (x : Fin ℓ → ℝ) (j : Fin ℓ) :
    (∑ i ∈ prefixBonds j, logMassIncrements x i) = x j - x ⟨0, j.pos⟩ := by
  let X (n : ℕ) := if h : n < ℓ then x ⟨n, h⟩ else 0
  have hs : (∑ i ∈ prefixBonds j, logMassIncrements x i) =
      ∑ k ∈ Finset.range j.val, (X (k + 1) - X k) := by
    apply Finset.sum_bij (fun i _ ↦ i.val)
    · intro i hi
      simpa only [prefixBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] using hi
    · intro i _ k _ h
      exact Fin.ext h
    · intro k hk
      have hkj := Finset.mem_range.mp hk
      refine ⟨⟨k, hkj.trans j.isLt⟩, ?_, rfl⟩
      simp only [prefixBonds, Finset.mem_filter, Finset.mem_univ, true_and, hkj]
    · intro i hi
      have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
      have hi₁ : i.val + 1 < ℓ := by omega
      let _ : NeZero ℓ := i.neZero
      have he : finRotate ℓ i = ⟨i.val + 1, hi₁⟩ := by
        apply Fin.ext
        rw [finRotate_apply, Fin.add_def]
        change (i.val + 1 % ℓ) % ℓ = i.val + 1
        rw [Nat.add_mod_mod, Nat.mod_eq_of_lt hi₁]
      rw [logMassIncrements, he]
      simp only [X, dite_eq_left hi₁, dite_eq_left i.isLt]
  have ht (n : ℕ) : (∑ k ∈ Finset.range n, (X (k + 1) - X k)) = X n - X 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hs, ht]
  simp only [X, dite_eq_left j.isLt, dite_eq_left j.pos]

/-- Bounds for all prefix sums imply a bound for any log-mass difference. -/
theorem abs_logMass_diff_le_of_prefix {ℓ : ℕ} {x : Fin ℓ → ℝ} {B : ℝ}
    (h : ∀ j, |∑ i ∈ prefixBonds j, logMassIncrements x i| ≤ B) :
    ∀ a b, |x a - x b| ≤ 2 * B := by
  intro a b
  have ha := h a
  have hb := h b
  rw [sum_prefixBonds_logMassIncrements] at ha hb
  exact (abs_sub_le (x a) (x ⟨0, a.pos⟩) (x b)).trans
    (by rw [abs_sub_comm (x ⟨0, a.pos⟩) (x b)]; linarith only [ha, hb])

end NHBandPoisson
