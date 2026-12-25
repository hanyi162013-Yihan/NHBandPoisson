module

public import NHBandPoisson.LocallyFiniteVagueOrderedAtoms

/-! Radial escape reduces a bounded spectral count to a finite prefix.
Eventual membership stability then gives exact equality of the counts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.LocallyFiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T1Space X]

theorem measure_orderedAtomObservation_eq_prefix {π : X → ℂ} (hπ : Continuous π)
    {p : ℕ → X} (hp : escapesSpectralBalls π p) {D : Set X} (hD : MeasurableSet D)
    (N : ℕ) (hOutside : ∀ q ≥ N, p q ∉ D) :
    (orderedAtomObservation hπ p).measure D = ∑ j ∈ Finset.range N, Measure.dirac (p j) D := by
  rw [orderedAtomObservation_measure_of_escape hπ hp, Measure.sum_apply _ hD, tsum_eq_sum (s := Finset.range N)]
  intro q hq
  have hN : N ≤ q := Nat.le_of_not_gt (fun h' ↦ hq (Finset.mem_range.mpr h'))
  rw [Measure.dirac_apply' _ hD, indicator_of_notMem (hOutside q hN)]

theorem eventually_measure_finiteOrderedAtoms_eq_of_membership {π : X → ℂ} (hπ : Continuous π)
    {p : ℕ → X} (hp : escapesSpectralBalls π p) (pₙ : ℕ → ℕ → X) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (hMono : ∀ n j k, j ≤ k → k < m n → ‖π (pₙ n j)‖ ≤ ‖π (pₙ n k)‖)
    (hT : Tendsto pₙ atTop (𝓝 p)) {D : Set X} (hD : MeasurableSet D)
    (r : ℕ) (hr : ∀ x ∈ D, ‖π x‖ ≤ r)
    (hMember : ∀ q, ∀ᶠ n in atTop, (pₙ n q ∈ D ↔ p q ∈ D)) :
    ∀ᶠ n in atTop,
      (finite (FiniteBorelObservation.ofAtoms (Finset.range (m n)) (pₙ n))).measure D =
        (orderedAtomObservation hπ p).measure D := by
  classical
  obtain ⟨N, hN⟩ := hp r
  have hOut : ∀ᶠ n in atTop, (r : ℝ) < ‖π (pₙ n N)‖ :=
    ((continuous_norm.comp hπ).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hT N)).eventually
      (lt_mem_nhds (hN N le_rfl))
  have hMembers : ∀ᶠ n in atTop, ∀ q : Fin N, (pₙ n q.val ∈ D ↔ p q.val ∈ D) :=
    eventually_all.mpr fun q ↦ hMember q.val
  have hTarget := measure_orderedAtomObservation_eq_prefix hπ hp hD N
    (fun q hq h ↦ (hN q hq).not_ge (hr _ h))
  filter_upwards [hm.eventually_ge_atTop (N + 1), hOut, hMembers] with n hn ho hmem
  rw [hTarget]
  change (∑ j ∈ Finset.range (m n), Measure.dirac (pₙ n j)) D = _
  rw [Measure.finsetSum_apply]
  calc
    _ = ∑ j ∈ Finset.range N, Measure.dirac (pₙ n j) D := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_of_succ_le hn))
      intro j hj hNot
      have hNj : N ≤ j := Nat.le_of_not_gt (fun h ↦ hNot (Finset.mem_range.mpr h))
      have hOutside : pₙ n j ∉ D := fun h ↦ (ho.trans_le (hMono n N j hNj (Finset.mem_range.mp hj))).not_ge (hr _ h)
      rw [Measure.dirac_apply' _ hD, indicator_of_notMem hOutside]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := hmem ⟨j, Finset.mem_range.mp hj⟩
      by_cases hIn : p j ∈ D
      · rw [Measure.dirac_apply_of_mem (h.mpr hIn), Measure.dirac_apply_of_mem hIn]
      · simp only [Measure.dirac_apply' _ hD, indicator_of_notMem hIn, indicator_of_notMem (fun h' ↦ hIn (h.mp h'))]

end NHBandPoisson.LocallyFiniteBorelObservation
