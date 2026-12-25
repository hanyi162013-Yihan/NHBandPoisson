module

public import PeriodicBands.OriginalScalarMiddleExteriorTail

/-! # A finite shifted row window as a zero-extended interval sum -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem sum_range_shifted_window {i d n : ℕ} (hBound : i + d < n) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range (d + 1), f (i + k)) =
      ∑ j ∈ Finset.range n, if i ≤ j ∧ j ≤ i + d then f j else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun k _ => i + k)
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro k hk l hl hEq
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨j - i, by simp only [Finset.mem_range]; omega, by omega⟩
  · intro k hk
    rfl

def scalarRowWindowTerm {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ)
    (i : Fin w) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if h : i.val ≤ n ∧ n ≤ i.val + 2 * w then a i ⟨n - i.val, by omega⟩ * f n else 0

theorem scalar_row_window_sum {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ)
    (i : Fin w) (f : ℕ → ℂ) :
    (∑ k : Fin (2 * w + 1), a i k * f (i.val + k.val)) =
      ∑ n ∈ Finset.range (3 * w), scalarRowWindowTerm a i f n := by
  have hAt (k : Fin (2 * w + 1)) : scalarRowWindowTerm a i f (i.val + k.val) = a i k * f (i.val + k.val) := by
    simp [scalarRowWindowTerm, show i.val ≤ i.val + k.val ∧ i.val + k.val ≤ i.val + 2 * w by omega]
  calc
    _ = ∑ k : Fin (2 * w + 1), scalarRowWindowTerm a i f (i.val + k.val) :=
      Finset.sum_congr rfl (fun k _ => (hAt k).symm)
    _ = ∑ k ∈ Finset.range (2 * w + 1), scalarRowWindowTerm a i f (i.val + k) :=
      Fin.sum_univ_eq_sum_range (fun k => scalarRowWindowTerm a i f (i.val + k)) (2 * w + 1)
    _ = ∑ n ∈ Finset.range (3 * w), if i.val ≤ n ∧ n ≤ i.val + 2 * w then scalarRowWindowTerm a i f n else 0 :=
      sum_range_shifted_window (by omega) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : i.val ≤ n ∧ n ≤ i.val + 2 * w <;> simp [scalarRowWindowTerm, h]

end PeriodicBands
