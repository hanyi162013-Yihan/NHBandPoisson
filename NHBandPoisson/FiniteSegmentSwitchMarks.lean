module

public import NHBandPoisson.DirectedSegmentSwitchMarks
public import NHBandPoisson.RealBisectorOrder
public import NHBandPoisson.FiniteSegmentSwitchTimes

/-! A valid witness grid enumerates the complete marked switch set.
The marks belong to the winners immediately before and after each
switch, in that order. -/

@[expose] public section

noncomputable section

open Function Filter Metric Set
open scoped Topology

namespace NHBandPoisson

def witnessGridMark {I : Type*} (x y : I → ℂ) (w : ℕ → I) (j : ℕ) : SegmentSwitchMark :=
  (witnessGridTime x w j,y (w j),y (w (j+1)))

set_option maxHeartbeats 11000000 in
theorem witnessGridMark_represents_directedSegmentSwitchMarks
    {I : Type*} [Finite I] (x y : I → ℂ) (t : ℕ → ℝ) (ht : StrictMono t)
    (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i) :
    let E := witnessGridChangeEdges m w
    let F (j : E) := witnessGridMark x y w j.val
    directedSegmentSwitchMarks x y r = range F ∧ Injective (Prod.fst ∘ F) := by
  intro E F
  have hTimes := witnessGridTime_represents_nearestTieTimes x t ht m r hA hB w hStrict hWitness
  have hRe (e : E) : (x (w e.val)).re < (x (w (e.val+1))).re :=
    re_lt_of_strict_distance_exchange (ht (Nat.lt_succ_self _))
      (hStrict e.val e.property.1.le (w (e.val+1)) e.property.2.symm)
      (hStrict (e.val+1) e.property.1 (w e.val) e.property.2)
  refine ⟨?_,hTimes.2⟩
  ext p
  constructor
  · intro hp
    have hT := time_mem_nearestTieTimes_of_directedSegmentSwitchMark hp
    rw [hTimes.1] at hT
    obtain ⟨e,he⟩ := hT
    change witnessGridTime x w e.val = p.1 at he
    have hCell := witnessGridTime_mem_cell x t ht m r hA hB w hStrict hWitness e.property
    rw [he] at hCell
    have hW := (nearestTie_witnessGrid_winners x t ht m r hA hB w hStrict hWitness e.property.1 hCell).2.2.2
    obtain ⟨i,j,hOrder,_,hMin,hEq,hMark⟩ := hp
    have hMinJ (k : I) : dist (x j) (p.1:ℂ) ≤ dist (x k) (p.1:ℂ) := hEq ▸ hMin k
    rcases hW i hMin with hi | hi <;> rcases hW j hMinJ with hj | hj
    · rw [hi,hj] at hOrder
      exact (lt_irrefl _ hOrder).elim
    · refine ⟨e,Prod.ext he ?_⟩
      change (y (w e.val),y (w (e.val+1))) = p.2
      rw [hMark,hi,hj]
    · rw [hi,hj] at hOrder
      exact ((hRe e).not_gt hOrder).elim
    · rw [hi,hj] at hOrder
      exact (lt_irrefl _ hOrder).elim
  · rintro ⟨e,rfl⟩
    have hCell := witnessGridTime_mem_cell x t ht m r hA hB w hStrict hWitness e.property
    have hW := nearestTie_witnessGrid_winners x t ht m r hA hB w hStrict hWitness e.property.1 hCell
    have hT : witnessGridTime x w e.val ∈ Ioo 0 r := (hTimes.1.symm ▸ mem_range_self e).2
    exact ⟨w e.val,w (e.val+1),hRe e,hT,hW.2.1,hW.2.2.1,rfl⟩

set_option maxHeartbeats 12000000 in
theorem witnessGridMark_tendsto_and_represents_directedSegmentSwitchMarks
    {I A : Type*} [Finite I] {l : Filter A} {x y : I → ℂ} {X Y : A → I → ℂ}
    (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 y)) (t : ℕ → ℝ) (ht : StrictMono t)
    (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i) :
    let E := witnessGridChangeEdges m w
    let F (a : A) (j : E) := witnessGridMark (X a) (Y a) w j.val
    Tendsto F l (𝓝 (fun j : E ↦ witnessGridMark x y w j.val)) ∧
      ∀ᶠ a in l, directedSegmentSwitchMarks (X a) (Y a) r = range (F a) ∧ Injective (Prod.fst ∘ F a) := by
  intro E F
  have hTime := (witnessGridTime_tendsto_and_represents_nearestTieTimes hX t ht m r hA hB w hStrict hWitness).1
  constructor
  · apply tendsto_pi_nhds.mpr
    intro j
    exact (tendsto_pi_nhds.mp hTime j).prodMk_nhds
      ((tendsto_pi_nhds.mp hY (w j.val)).prodMk_nhds (tendsto_pi_nhds.mp hY (w (j.val+1))))
  · filter_upwards [eventually_valid_segmentWitnessGrid hX t ht.monotone m r hA hB w hStrict hWitness] with a ha
    exact witnessGridMark_represents_directedSegmentSwitchMarks (X a) (Y a) t ht m r hA hB w ha.1 ha.2

end NHBandPoisson
