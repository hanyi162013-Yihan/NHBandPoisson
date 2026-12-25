module

public import PeriodicBands.ScalarWordPrefix
public import PeriodicBands.EuclideanMatrixAlgebra

/-! # Scalar trajectories and causal linear evaluations for arbitrary row words -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

def scalarWordTrajectory {w : ℕ} (hw : 0 < w) (a : ℕ → Fin (2 * w + 1) → ℂ)
    (z : ℂ) (u : Fin (2 * w) → ℂ) (n : ℕ) : ℂ :=
  if h : n < 2 * w then u ⟨n, h⟩ else scalarWordState a z u (n - 2 * w + 1) ⟨2 * w - 1, by omega⟩

theorem scalar_word_state_trajectory {w : ℕ} (hw : 0 < w) (a : ℕ → Fin (2 * w + 1) → ℂ)
    (z : ℂ) (u : Fin (2 * w) → ℂ) (n : ℕ) (i : Fin (2 * w)) :
    scalarWordState a z u n i = scalarWordTrajectory hw a z u (n + i.val) := by
  induction n generalizing i with
  | zero =>
    rw [scalar_word_state_zero]
    simp only [Nat.zero_add, scalarWordTrajectory, i.isLt, dite_true]
  | succ n ih =>
    by_cases hi : i.val + 1 < 2 * w
    · rw [scalar_word_state_succ, scalar_transfer_shift_row _ _ _ i hi, ih]
      congr 1
      change n + (i.val + 1) = n + 1 + i.val
      omega
    · have hLast : i = (⟨2 * w - 1, by omega⟩ : Fin (2 * w)) := Fin.ext (by change i.val = 2 * w - 1; omega)
      rw [hLast]
      have hOutside : ¬(n + 1 + (2 * w - 1) < 2 * w) := by omega
      have hTime : n + 1 + (2 * w - 1) - 2 * w + 1 = n + 1 := by omega
      simp only [scalarWordTrajectory, hOutside, dite_false, hTime]

theorem scalar_word_trajectory_initial {w : ℕ} (hw : 0 < w) (a : ℕ → Fin (2 * w + 1) → ℂ)
    (z : ℂ) (u : Fin (2 * w) → ℂ) (i : Fin (2 * w)) : scalarWordTrajectory hw a z u i.val = u i := by
  simp only [scalarWordTrajectory, i.isLt, dite_true]

theorem scalar_word_trajectory_recurrence {w : ℕ} (hw : 0 < w) (a : ℕ → Fin (2 * w + 1) → ℂ)
    (z : ℂ) (u : Fin (2 * w) → ℂ) (n : ℕ) (hEndpoint : a n ⟨2 * w, by omega⟩ ≠ 0) :
    (∑ k : Fin (2 * w + 1), a n k * scalarWordTrajectory hw a z u (n + k.val)) =
      z * scalarWordTrajectory hw a z u (n + w) := by
  have hEnd := scalar_transfer_endpoint_equation hw (a n) z (scalarWordState a z u n) hEndpoint
  rw [← scalar_word_state_succ] at hEnd
  simp_rw [scalar_word_state_trajectory hw] at hEnd
  have hTime : n + 1 + (2 * w - 1) = n + 2 * w := by omega
  simp only [Fin.val_mk, hTime] at hEnd
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  exact (add_comm _ _).trans hEnd

theorem scalar_word_trajectory_causal {w : ℕ} (hw : 0 < w) (a b : ℕ → Fin (2 * w + 1) → ℂ)
    (z : ℂ) (u : Fin (2 * w) → ℂ) (q : ℕ) (h : ∀ t < q + 1 - 2 * w, a t = b t) :
    scalarWordTrajectory hw a z u q = scalarWordTrajectory hw b z u q := by
  by_cases hq : q < 2 * w
  · simp only [scalarWordTrajectory, hq, dite_true]
  · simp only [scalarWordTrajectory, hq, dite_false, scalarWordState]
    have hTime : q - 2 * w + 1 = q + 1 - 2 * w := by omega
    rw [scalar_word_prefix_congr a b z (q - 2 * w + 1) (by intro t ht; exact h t (hTime ▸ ht))]

def scalarWordTrajectoryFunctional {w : ℕ} (hw : 0 < w) (a : ℕ → Fin (2 * w + 1) → ℂ)
    (z : ℂ) (n : ℕ) : EuclideanSpace ℂ (Fin (2 * w)) →ₗ[ℂ] ℂ :=
  if h : n < 2 * w then (EuclideanSpace.proj ⟨n, h⟩).toLinearMap else
    (EuclideanSpace.proj (⟨2 * w - 1, by omega⟩ : Fin (2 * w))).toLinearMap ∘ₗ
      (scalarWordPrefix a z (n - 2 * w + 1)).toEuclideanLin

theorem scalar_word_trajectory_functional_apply {w : ℕ} (hw : 0 < w) (a : ℕ → Fin (2 * w + 1) → ℂ)
    (z : ℂ) (n : ℕ) (u : EuclideanSpace ℂ (Fin (2 * w))) :
    scalarWordTrajectoryFunctional hw a z n u = scalarWordTrajectory hw a z (fun i => u i) n := by
  by_cases h : n < 2 * w <;>
    simp only [scalarWordTrajectoryFunctional, scalarWordTrajectory, h, dite_true, dite_false] <;> rfl

end PeriodicBands
