module

public import NHBandPoisson.FiniteNearestTieGrid
public import NHBandPoisson.FiniteSegmentWinnerStability

/-! A grid that witnesses every winning label counts all geometric
changes, irrespective of how wide its cells are. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem strictNearestAt_unique {I : Type*} {x : I → ℂ} {t : ℝ} {i j : I}
    (hi : strictNearestAt x i t) (hj : strictNearestAt x j t) : i = j := by
  by_contra hNe
  exact (hi j (Ne.symm (show i ≠ j from hNe))).not_gt (hj i hNe)

private theorem strictNearestAt_of_strict_left_of_minimal_right
    {I : Type*} {x : I → ℂ} {i : I} {a b t : ℝ}
    (hA : strictNearestAt x i a) (hB : ∀ j, dist (x i) (b : ℂ) ≤ dist (x j) (b : ℂ))
    (ha : a ≤ t) (hb : t < b) :
    strictNearestAt x i t := by
  intro j hj
  have h₀ := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (hA j hj))
  have h₁ := sub_nonpos.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hB j))
  have h := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hb) h₀)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) h₁)
  rw [← dist_sq_diff_affine_on_interval] at h
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (sub_neg.mp
    (neg_of_mul_neg_right h (sub_nonneg.mpr (ha.trans hb.le))))

private theorem strictNearestAt_of_minimal_left_of_strict_right
    {I : Type*} {x : I → ℂ} {i : I} {a b t : ℝ}
    (hA : ∀ j, dist (x i) (a : ℂ) ≤ dist (x j) (a : ℂ)) (hB : strictNearestAt x i b)
    (ha : a < t) (hb : t ≤ b) :
    strictNearestAt x i t := by
  intro j hj
  have h₀ := sub_nonpos.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hA j))
  have h₁ := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (hB j hj))
  have h := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) h₀)
    (mul_neg_of_pos_of_neg (sub_pos.mpr ha) h₁)
  rw [← dist_sq_diff_affine_on_interval] at h
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (sub_neg.mp
    (neg_of_mul_neg_right h (sub_nonneg.mpr (ha.le.trans hb))))

theorem nearestTie_witnessGrid_winners
    {I : Type*} (x : I → ℂ) (t : ℕ → ℝ) (ht : StrictMono t)
    (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i)
    {j : ℕ} (hj : j < m) {s : ℝ} (hs : s ∈ nearestTieTimes x ∩ Ioo (t j) (t (j+1))) :
    w j ≠ w (j+1) ∧
      (∀ k, dist (x (w j)) (s : ℂ) ≤ dist (x k) (s : ℂ)) ∧
      dist (x (w j)) (s : ℂ) = dist (x (w (j+1))) (s : ℂ) ∧
      ∀ q : I, (∀ k, dist (x q) (s : ℂ) ≤ dist (x k) (s : ℂ)) → q = w j ∨ q = w (j+1) := by
  obtain ⟨⟨i,k,hNe,hMin,hEq⟩,hs⟩ := hs
  have hsR : s ∈ Icc 0 r := ⟨by rw [← hA]; exact (ht.monotone (Nat.zero_le j)).trans hs.1.le,
    by rw [← hB]; exact hs.2.le.trans (ht.monotone (show j+1 ≤ m from hj))⟩
  have hBound (q : I) (hQ : ∀ a : I, dist (x q) (s : ℂ) ≤ dist (x a) (s : ℂ)) :
      q = w j ∨ q = w (j+1) := by
    obtain ⟨l,hl,hWL⟩ := hWitness q ⟨s,hsR,hQ⟩
    have hL : strictNearestAt x q (t l) := hWL ▸ hStrict l hl
    by_cases hlj : l ≤ j
    · exact Or.inl (strictNearestAt_unique
        (strictNearestAt_of_strict_left_of_minimal_right hL hQ (ht.monotone hlj) hs.1)
        (hStrict j hj.le))
    · have hjl : j+1 ≤ l := by omega
      exact Or.inr (strictNearestAt_unique
        (strictNearestAt_of_minimal_left_of_strict_right hQ hL hs.2 (ht.monotone hjl))
        (hStrict (j+1) hj))
  have hMinK (l : I) : dist (x k) (s : ℂ) ≤ dist (x l) (s : ℂ) := hEq ▸ hMin l
  have hMatch : (i = w j ∧ k = w (j+1)) ∨ (i = w (j+1) ∧ k = w j) := by
    rcases hBound i hMin with hi | hi <;> rcases hBound k hMinK with hk | hk
    · exact (hNe (hi.trans hk.symm)).elim
    · exact Or.inl ⟨hi,hk⟩
    · exact Or.inr ⟨hi,hk⟩
    · exact (hNe (hi.trans hk.symm)).elim
  rcases hMatch with ⟨hi,hk⟩ | ⟨hi,hk⟩
  · exact ⟨by simpa only [hi,hk] using hNe, by simpa only [hi] using hMin,
      by simpa only [hi,hk] using hEq, hBound⟩
  · exact ⟨by simpa only [hi,hk] using hNe.symm, by simpa only [hk] using hMinK,
      by simpa only [hi,hk] using hEq.symm, hBound⟩


theorem nearestTie_eq_witnessGrid_pair
    {I : Type*} (x : I → ℂ) (t : ℕ → ℝ) (ht : StrictMono t)
    (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i)
    {j : ℕ} (hj : j < m) {s : ℝ} (hs : s ∈ nearestTieTimes x ∩ Ioo (t j) (t (j+1))) :
    w j ≠ w (j+1) ∧ dist (x (w j)) (s : ℂ) = dist (x (w (j+1))) (s : ℂ) := by
  have h := nearestTie_witnessGrid_winners x t ht m r hA hB w hStrict hWitness hj hs
  exact ⟨h.1,h.2.2.1⟩

theorem strictNearestAt_witnessGrid_before_after
    {I : Type*} (x : I → ℂ) (t : ℕ → ℝ) (ht : StrictMono t)
    (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i)
    {j : ℕ} (hj : j < m) {s : ℝ} (hs : s ∈ nearestTieTimes x ∩ Ioo (t j) (t (j+1))) :
    (∀ q ∈ Ico (t j) s, strictNearestAt x (w j) q) ∧
      ∀ q ∈ Ioc s (t (j+1)), strictNearestAt x (w (j+1)) q := by
  have ⟨_,hMin,hEq,_⟩ := nearestTie_witnessGrid_winners x t ht m r hA hB w hStrict hWitness hj hs
  refine ⟨fun q hq ↦ strictNearestAt_of_strict_left_of_minimal_right (hStrict j hj.le) hMin hq.1 hq.2,?_⟩
  intro q hq
  have hRight (k : I) : dist (x (w (j+1))) (s:ℂ) ≤ dist (x k) (s:ℂ) := hEq ▸ hMin k
  exact strictNearestAt_of_minimal_left_of_strict_right hRight (hStrict (j+1) hj) hq.1 hq.2

set_option maxHeartbeats 11000000 in
theorem gridNearestChanges_eq_ncard_nearestTieTimes_of_witnesses
    {I : Type*} [Finite I] [DecidableEq I] (x : I → ℂ)
    (h0 : Injective (fun i ↦ dist (x i) (0 : ℂ)))
    (t : ℕ → ℝ) (ht : StrictMono t) (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i) :
    (∑ j ∈ Finset.range m, if w j ≠ w (j+1) then 1 else 0 : ℕ) =
      (nearestTieTimes x ∩ Ioo 0 r).ncard := by
  rw [← hA, ← hB]
  apply gridNearestChanges_eq_ncard_nearestTieTimes_of_subsingleton_cells x h0 t ht m w hStrict
  intro j hj
  intro a ha b hb
  have hhA := nearestTie_eq_witnessGrid_pair x t ht m r hA hB w hStrict hWitness hj ha
  have hhB := nearestTie_eq_witnessGrid_pair x t ht m r hA hB w hStrict hWitness hj hb
  exact equalDistanceTimes_subsingleton (fun he ↦ hhA.1 (h0 he)) hhA.2 hhB.2

end NHBandPoisson
