module

public import NHBandPoisson.FiniteSegmentWitnessGrid

/-! A finite witness grid persists under perturbations and preserves
the number of geometric nearest changes. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_strictNearestAt_of_tendsto {A I : Type*} [Finite I]
    {F : A → I → ℂ} {x : I → ℂ} {l : Filter A} (h : Tendsto F l (𝓝 x))
    {i : I} {t : ℝ} (hi : strictNearestAt x i t) :
    ∀ᶠ a in l, strictNearestAt (F a) i t := by
  have hDist (j : I) : Tendsto (fun a ↦ dist (F a j) (t : ℂ)) l (𝓝 (dist (x j) (t : ℂ))) :=
    (tendsto_pi_nhds.mp h j).dist tendsto_const_nhds
  apply eventually_all.mpr
  intro j
  by_cases hj : j ≠ i
  · exact ((hDist i).eventually_lt (hDist j) (hi j hj)).mono (fun _ hp _ ↦ hp)
  · exact Eventually.of_forall (fun _ h' ↦ (hj h').elim)

set_option maxHeartbeats 9000000 in
theorem eventually_eq_geometricSwitchCount_of_witness_grid
    {A I : Type*} [Finite I] [DecidableEq I]
    {F : A → I → ℂ} {x : I → ℂ} {l : Filter A} (h : Tendsto F l (𝓝 x))
    (h0 : Injective (fun i ↦ dist (x i) (0 : ℂ)))
    (r : ℝ) (t : ℕ → ℝ) (ht : StrictMono t) (m : ℕ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i) :
    ∀ᶠ a in l, segmentWinnerLabels (F a) r = segmentWinnerLabels x r ∧
      (nearestTieTimes (F a) ∩ Ioo 0 r).ncard = (nearestTieTimes x ∩ Ioo 0 r).ncard := by
  have hLimit (i : I) (hi : i ∈ segmentWinnerLabels x r) : ∃ s ∈ Icc 0 r, strictNearestAt x i s := by
    obtain ⟨j,hj,hw⟩ := hWitness i hi
    have hn : t j ∈ Icc 0 r := by
      rw [← hA,← hB]
      exact ⟨ht.monotone (Nat.zero_le j),ht.monotone hj⟩
    exact ⟨t j,hn,hw ▸ hStrict j hj⟩
  have hWin := eventually_eq_segmentWinnerLabels_of_tendsto r h hLimit
  have hNodes : ∀ᶠ a in l, ∀ j : Fin (m+1), strictNearestAt (F a) (w j.val) (t j.val) :=
    eventually_all.mpr fun j ↦ eventually_strictNearestAt_of_tendsto h
      (hStrict j.val (Nat.le_of_lt_succ j.isLt))
  have hDistinct : ∀ᶠ a in l, Injective (fun i ↦ dist (F a i) (0 : ℂ)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hNe : i = j
    · exact Eventually.of_forall (fun _ _ ↦ hNe)
    · have hDist (q : I) : Tendsto (fun a ↦ dist (F a q) (0 : ℂ)) l (𝓝 (dist (x q) (0 : ℂ))) :=
        (tendsto_pi_nhds.mp h q).dist tendsto_const_nhds
      have hOpen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
      have hp := ((hDist i).prodMk_nhds (hDist j)).eventually
        (hOpen.mem_nhds (show (dist (x i) 0,dist (x j) 0) ∈ _ from (fun he ↦ hNe (h0 he))))
      exact hp.mono fun _ ha he ↦ (ha he).elim
  have hCount := gridNearestChanges_eq_ncard_nearestTieTimes_of_witnesses x h0 t ht m r hA hB w hStrict hWitness
  filter_upwards [hWin,hNodes,hDistinct] with a ha hNa hIa
  refine ⟨ha,?_⟩
  have hC := gridNearestChanges_eq_ncard_nearestTieTimes_of_witnesses (F a) hIa t ht m r hA hB w
    (fun j hj ↦ hNa ⟨j,Nat.lt_succ_of_le hj⟩) (fun i hi ↦ hWitness i (ha ▸ hi))
  exact hC.symm.trans hCount

end NHBandPoisson
