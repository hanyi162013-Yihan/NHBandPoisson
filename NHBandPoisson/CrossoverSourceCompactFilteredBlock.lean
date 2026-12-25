module

public import NHBandPoisson.CrossoverSourceCompactFilterTail
public import NHBandPoisson.CrossoverCyclicWeightedReadout

/-! The two adjacent retained inverse-filter values are one forward
free block. The terminal endpoint is the location of the conjugator. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def crossoverSourceCompactFilteredBlockPair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℕ) (a b : ℝ) (x : Fin (K + 1) → E) : E × E :=
  (∑ j : Fin K, (b * a ^ j.val) • x ⟨K - (j.val + 1), by omega⟩,
   ∑ j : Fin K, (b * a ^ j.val) • x ⟨K - j.val, by omega⟩)

theorem crossoverSourceCompactFilteredBlockPair_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L K : ℕ} [NeZero L] (h : K + 1 ≤ L) (a b : ℝ) (z : Fin L → E) (start : Fin L) :
    let p : Fin L → Fin L := (finRotate L).symm
    let i := ginibreCyclicWindowIndex h start (Fin.last K)
    crossoverSourceCompactFilteredBlockPair K a b (z ∘ ginibreCyclicWindowIndex h start) =
      (b • ginibreCyclicGeometricSum p a K z (p i), b • ginibreCyclicGeometricSum p a K z i) := by
  intro p i
  have hFirst (j : Fin K) :
      (p^[j.val]) (p i) = ginibreCyclicWindowIndex h start ⟨K - (j.val + 1), by omega⟩ := by
    unfold i p
    rw [← Function.iterate_succ_apply]
    exact iterate_ginibreCyclicWindowIndex h start (Fin.last K) (j.val + 1) (by
      change j.val + 1 ≤ K
      omega)
  have hSecond (j : Fin K) :
      (p^[j.val]) i = ginibreCyclicWindowIndex h start ⟨K - j.val, by omega⟩ := by
    exact iterate_ginibreCyclicWindowIndex h start (Fin.last K) j.val (by
      change j.val ≤ K
      omega)
  apply Prod.ext
  · change (∑ j : Fin K, (b * a^j.val) • z (ginibreCyclicWindowIndex h start ⟨K - (j.val+1), by omega⟩)) =
      b • ginibreCyclicGeometricSum p a K z (p i)
    simp only [ginibreCyclicGeometricSum, Finset.smul_sum, ← Fin.sum_univ_eq_sum_range, smul_smul, hFirst]
  · change (∑ j : Fin K, (b * a^j.val) • z (ginibreCyclicWindowIndex h start ⟨K - j.val, by omega⟩)) =
      b • ginibreCyclicGeometricSum p a K z i
    simp only [ginibreCyclicGeometricSum, Finset.smul_sum, ← Fin.sum_univ_eq_sum_range, smul_smul, hSecond]

theorem crossoverSourceCompactFilteredBlock_terminal_bijective {L K : ℕ} [NeZero L]
    (h : K + 1 ≤ L) :
    Function.Bijective (fun start : Fin L ↦ ginibreCyclicWindowIndex h start (Fin.last K)) := by
  let e : Fin L ≃ Fin L := finCycle (Fin.castLE h (Fin.last K))
  have hEq (start : Fin L) : ginibreCyclicWindowIndex h start (Fin.last K) = e start := by
    simp only [e, ginibreCyclicWindowIndex, finCycle_apply, add_comm]
  rw [funext hEq]
  exact e.bijective

end NHBandPoisson
