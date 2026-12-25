module

public import NHBandPoisson.FiniteSegmentWitnessGrid
public import NHBandPoisson.PoissonSegmentSwitchTail

/-! Each winning label occupies a single interval. A witness grid
therefore has one more distinct winner than geometric changes. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Metric Set

namespace NHBandPoisson

theorem ncard_segmentWinnerLabels_eq_ncard_nearestTieTimes_add_one_of_witnesses
    {I : Type*} [Finite I] [DecidableEq I] (x : I → ℂ)
    (h0 : Injective (fun i ↦ dist (x i) (0 : ℂ)))
    (t : ℕ → ℝ) (ht : StrictMono t) (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i) :
    (segmentWinnerLabels x r).ncard = (nearestTieTimes x ∩ Ioo 0 r).ncard+1 := by
  have hGrid := gridNearestChanges_eq_ncard_nearestTieTimes_of_witnesses x h0 t ht m r hA hB w hStrict hWitness
  have hCount := adjacentChangeCount_succ_eq_card_range_of_contiguous w m (by
    intro i j k hij hjk hkm he
    have hI := hStrict i (hij.trans (hjk.trans hkm))
    have hK := hStrict k hkm
    rw [← he] at hK
    exact strictNearestAt_unique (hStrict j (hjk.trans hkm))
      (strictNearestAt_of_same_endpoint hI hK ⟨ht.monotone hij,ht.monotone hjk⟩))
  have hF : segmentWinnerLabels x r = (↑((Finset.range (m+1)).image w) : Set I) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := hWitness i hi
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),he⟩
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
      subst i
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hT : t j ∈ Icc 0 r := by
        rw [← hA,← hB]
        exact ⟨ht.monotone (Nat.zero_le _),ht.monotone hj'⟩
      refine ⟨t j,hT,fun k ↦ ?_⟩
      by_cases hk : k = w j
      · rw [hk]
      · exact (hStrict j hj' k hk).le
  rw [hF,ncard_coe_finset,← hCount,hGrid]

end NHBandPoisson
