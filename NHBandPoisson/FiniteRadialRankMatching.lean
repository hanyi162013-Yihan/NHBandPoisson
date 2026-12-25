module

public import NHBandPoisson.FiniteStrictRanks
public import NHBandPoisson.FinitePositiveLabelCore

/-! A sufficiently accurate match to distinct finite radial values
preserves the radial ranks. -/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace NHBandPoisson

theorem exists_pos_gap_of_finite_scores {J : Type*} [Fintype J] (q : J → ℝ) :
    ∃ d > 0, ∀ i j, q i < q j → d ≤ q j - q i := by
  classical
  let S := (Finset.univ : Finset (J × J)).filter (fun ij ↦ q ij.1 < q ij.2)
  let g (ij : J × J) := q ij.2 - q ij.1
  have hPos (ij : J × J) (h : ij ∈ S) : 0 < g ij :=
    sub_pos.mpr (Finset.mem_filter.mp h).2
  obtain ⟨d, hd, hD⟩ := exists_pos_le_all_finset_of_positive S g hPos
  exact ⟨d, hd, fun i j hij ↦ hD (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩

theorem finiteStrictRank_eq_of_order_match {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (e : I ≃ J)
    (hOrder : ∀ i j, p i < p j ↔ q (e i) < q (e j)) (i : I) :
    finiteStrictRank p i = finiteStrictRank q (e i) := by
  unfold finiteStrictRank
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun j ↦ hOrder j i))

theorem finiteStrictRank_eq_of_close_match {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (e : I ≃ J) (hQ : Injective q)
    {r d : ℝ} (hrd : 2 * r < d)
    (hGap : ∀ i j, q i < q j → d ≤ q j - q i)
    (hNear : ∀ i, |p i - q (e i)| ≤ r) (i : I) :
    finiteStrictRank p i = finiteStrictRank q (e i) := by
  have hOrder (a b : I) (hab : q (e a) < q (e b)) : p a < p b := by
    have h := hGap _ _ hab
    obtain ⟨_, ha⟩ := abs_le.mp (hNear a)
    obtain ⟨hb, _⟩ := abs_le.mp (hNear b)
    linarith only [h, ha, hb, hrd]
  apply finiteStrictRank_eq_of_order_match p q e _ i
  intro a b
  refine ⟨fun h ↦ ?_, hOrder a b⟩
  rcases lt_trichotomy (q (e a)) (q (e b)) with hlt | he | hgt
  · exact hlt
  · exact (h.ne (congrArg p (e.injective (hQ he)))).elim
  · exact (lt_asymm h (hOrder b a hgt)).elim

end NHBandPoisson
