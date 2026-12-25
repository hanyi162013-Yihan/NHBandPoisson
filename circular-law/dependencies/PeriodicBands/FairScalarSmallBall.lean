module

public import PeriodicBands.CentralBinomialDecay
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Probability.Distributions.Uniform

/-! # The fair-choice antichain step in Appendix C.4

Positive increments at least beta cannot have two comparable subsets whose
sums fall in one half-open interval of length beta. Sperner's theorem then
gives the scalar concentration bound for uniform subset choices.
This module does not yet perform the original-law selector decomposition.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace PeriodicBands

def subsetSumWindow {k : ℕ} (a : Fin k → ℝ) (u β : ℝ) : Finset (Finset (Fin k)) := by
  classical
  exact Finset.univ.filter (fun s => u ≤ ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i < u + β)

theorem subsetSumWindow_antichain {k : ℕ} (a : Fin k → ℝ) {u β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, β ≤ a i) :
    IsAntichain (· ⊆ ·) (subsetSumWindow a u β : Set (Finset (Fin k))) := by
  classical
  intro s hs t ht hne hsub
  have hs' := (Finset.mem_filter.mp hs).2
  have ht' := (Finset.mem_filter.mp ht).2
  have hnot : ¬ t ⊆ s := fun h => hne (Finset.Subset.antisymm hsub h)
  obtain ⟨j, hjt, hjs⟩ := Finset.not_subset.mp hnot
  have hm : a j + ∑ i ∈ s, a i ≤ ∑ i ∈ t, a i := by
    rw [← Finset.sum_insert hjs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hjt hsub)
      (fun i _ _ => (hβ.le.trans (ha i)))
  linarith [ha j]

theorem subsetSumWindow_card_bound {k : ℕ} (a : Fin k → ℝ) {u β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, β ≤ a i) :
    (subsetSumWindow a u β).card ≤ k.choose (k / 2) := by
  simpa using (subsetSumWindow_antichain a hβ ha).sperner

def fairSubsetMeasure (k : ℕ) : Measure (Finset (Fin k)) :=
  Measure.uniformOfFinset Finset.univ

theorem fairSubsetMeasure_window {k : ℕ} (a : Fin k → ℝ) (u β : ℝ) :
    (fairSubsetMeasure k).real {s | u ≤ ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i < u + β} =
      (subsetSumWindow a u β).card / (2 : ℝ) ^ k := by
  classical
  rw [Measure.real, fairSubsetMeasure, Measure.uniformOfFinset_apply]
  simp [subsetSumWindow, ENNReal.toReal_div]

theorem fair_subset_scalar_smallBall {k : ℕ} (a : Fin k → ℝ) {u β : ℝ}
    (hβ : 0 < β) (ha : ∀ i, β ≤ a i) :
    (fairSubsetMeasure k).real {s | u ≤ ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i < u + β} ≤
      Real.sqrt 2 / Real.sqrt (k + 1) := by
  rw [fairSubsetMeasure_window]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast subsetSumWindow_card_bound a hβ ha)
    (by positivity)).trans (middle_choose_probability_decay k)

end PeriodicBands
