module

public import PeriodicBands.ScalarRecurrenceVariance
public import PeriodicBands.ScalarGlobalGaussianSampling

/-! # The actual finite recurrence variance row sum equals its physical-window variance sum -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem scalar_recurrence_noise_variance_row_sum {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (i : Fin n) :
    (∑ p, scalarRecurrenceNoiseVariance θ i p) = ∑ k, θ i k ^ 2 / (2 * w + 1 : ℝ) := by
  classical
  let selected := Finset.univ.filter (fun p : Fin (n + 2 * w) => i.val ≤ p.val ∧ p.val ≤ i.val + 2 * w)
  have hFilter : (∑ p ∈ selected, scalarRecurrenceNoiseVariance θ i p) = ∑ p, scalarRecurrenceNoiseVariance θ i p := by
    rw [show selected = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : i.val ≤ p.val ∧ p.val ≤ i.val + 2 * w
    · exact if_pos hp
    · simp only [if_neg hp, scalar_recurrence_noise_variance_outside θ i p hp]
  have hBij : (∑ k, θ i k ^ 2 / (2 * w + 1 : ℝ)) = ∑ p ∈ selected, scalarRecurrenceNoiseVariance θ i p := by
    apply Finset.sum_bij (fun k _ => scalarGaussianWindowColumn i k)
    · intro k _
      change scalarGaussianWindowColumn i k ∈ Finset.univ.filter _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scalarGaussianWindowColumn]
      have hk := k.isLt
      omega
    · intro k _ l _ h
      exact scalar_gaussian_window_column_injective i h
    · intro p hp
      change p ∈ Finset.univ.filter _ at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨⟨p.val - i.val, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change i.val + (p.val - i.val) = p.val
      omega
    · intro k _
      rw [scalar_recurrence_noise_variance_in_window θ i (scalarGaussianWindowColumn i k)
        (by dsimp only [scalarGaussianWindowColumn]; have hk := k.isLt; omega)]
      congr 2
      apply congrArg (θ i)
      apply Fin.ext
      change k.val = i.val + k.val - i.val
      omega
  exact hFilter.symm.trans hBij.symm

end PeriodicBands
