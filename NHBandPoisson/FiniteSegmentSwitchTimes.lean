module

public import NHBandPoisson.RealBisectorTime
public import NHBandPoisson.GeometricSwitchCountStability

/-! A finite witness grid labels each actual switch by its grid
edge. Each labelled position depends continuously on the points. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def witnessGridChangeEdges {I : Type*} (m : ℕ) (w : ℕ → I) : Set ℕ :=
  {j | j < m ∧ w j ≠ w (j+1)}

theorem finite_witnessGridChangeEdges {I : Type*} (m : ℕ) (w : ℕ → I) :
    (witnessGridChangeEdges m w).Finite :=
  (finite_Iio m).subset (fun _ h ↦ h.1)

def witnessGridTime {I : Type*} (x : I → ℂ) (w : ℕ → I) (j : ℕ) : ℝ :=
  realBisectorTime (x (w j),x (w (j+1)))

theorem witnessGridTime_mem_cell
    {I : Type*} [Finite I] (x : I → ℂ) (t : ℕ → ℝ) (ht : StrictMono t)
    (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i)
    {j : ℕ} (hj : j ∈ witnessGridChangeEdges m w) :
    witnessGridTime x w j ∈ nearestTieTimes x ∩ Ioo (t j) (t (j+1)) := by
  obtain ⟨a,ha⟩ := (nearestTieTimes_inter_Ioo_nonempty_iff (ht (Nat.lt_succ_self j))
    (hStrict j hj.1.le) (hStrict (j+1) hj.1)).mpr hj.2
  have hRe : (x (w (j+1))).re ≠ (x (w j)).re :=
    re_ne_of_strict_distance_exchange (hStrict j hj.1.le (w (j+1)) hj.2.symm)
      (hStrict (j+1) hj.1 (w j) hj.2)
  have hD := nearestTie_eq_witnessGrid_pair x t ht m r hA hB w hStrict hWitness hj.1 ha
  have hEq : witnessGridTime x w j = a := realBisectorTime_eq_of_dist_eq hRe hD.2
  rwa [hEq]

set_option maxHeartbeats 10500000 in
theorem witnessGridTime_represents_nearestTieTimes
    {I : Type*} [Finite I] (x : I → ℂ) (t : ℕ → ℝ) (ht : StrictMono t)
    (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i) :
    let E := witnessGridChangeEdges m w
    let F (j : E) := witnessGridTime x w j.val
    nearestTieTimes x ∩ Ioo 0 r = range F ∧ Injective F := by
  intro E F
  have hRe (j : E) : (x (w (j.val+1))).re ≠ (x (w j.val)).re :=
    re_ne_of_strict_distance_exchange
      (hStrict j.val j.property.1.le (w (j.val+1)) j.property.2.symm)
      (hStrict (j.val+1) j.property.1 (w j.val) j.property.2)
  have hLocation (j : E) : F j ∈ nearestTieTimes x ∩ Ioo (t j.val) (t (j.val+1)) :=
    witnessGridTime_mem_cell x t ht m r hA hB w hStrict hWitness j.property
  constructor
  · ext a
    constructor
    · intro ha
      have haI : a ∈ Ioo (t 0) (t m) := by simpa only [hA,hB] using ha.2
      have haN : ∀ j ≤ m, t j ≠ a := fun j hj he ↦
        not_mem_nearestTieTimes_of_strictNearestAt (hStrict j hj) (he.symm ▸ ha.1)
      obtain ⟨j,hj,hja,haj⟩ := exists_gridCell_of_ne_nodes haI haN
      have hD := nearestTie_eq_witnessGrid_pair x t ht m r hA hB w hStrict hWitness hj ⟨ha.1,hja,haj⟩
      let j' : E := ⟨j,hj,hD.1⟩
      exact ⟨j',realBisectorTime_eq_of_dist_eq (hRe j') hD.2⟩
    · rintro ⟨j,rfl⟩
      have h := hLocation j
      refine ⟨h.1,?_⟩
      rw [← hA,← hB]
      exact ⟨(ht.monotone (Nat.zero_le j.val)).trans_lt h.2.1,
        h.2.2.trans_le (ht.monotone (show j.val+1 ≤ m from j.property.1))⟩
  · intro i j he
    apply Subtype.ext
    have hi := (hLocation i).2
    have hj := (hLocation j).2
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hi.2.not_ge ((ht.monotone (show i.val+1 ≤ j.val from h)).trans (he.symm ▸ hj.1.le))).elim
    · exact h
    · exact (hj.2.not_ge ((ht.monotone (show j.val+1 ≤ i.val from h)).trans (he ▸ hi.1.le))).elim

theorem eventually_valid_segmentWitnessGrid
    {I A : Type*} [Finite I] {l : Filter A} {x : I → ℂ} {X : A → I → ℂ}
    (hX : Tendsto X l (𝓝 x)) (t : ℕ → ℝ) (ht : Monotone t)
    (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i) :
    ∀ᶠ a in l, (∀ j ≤ m, strictNearestAt (X a) (w j) (t j)) ∧
      ∀ i ∈ segmentWinnerLabels (X a) r, ∃ j ≤ m, w j = i := by
  have hLimit (i : I) (hi : i ∈ segmentWinnerLabels x r) : ∃ s ∈ Icc 0 r, strictNearestAt x i s := by
    obtain ⟨j,hj,hw⟩ := hWitness i hi
    have hn : t j ∈ Icc 0 r := by
      rw [← hA,← hB]
      exact ⟨ht (Nat.zero_le j),ht hj⟩
    exact ⟨t j,hn,hw ▸ hStrict j hj⟩
  have hWin := eventually_eq_segmentWinnerLabels_of_tendsto r hX hLimit
  have hNodes : ∀ᶠ a in l, ∀ j : Fin (m+1), strictNearestAt (X a) (w j.val) (t j.val) :=
    eventually_all.mpr fun j ↦ eventually_strictNearestAt_of_tendsto hX
      (hStrict j.val (Nat.le_of_lt_succ j.isLt))
  filter_upwards [hWin,hNodes] with a ha hNa
  exact ⟨fun j hj ↦ hNa ⟨j,Nat.lt_succ_of_le hj⟩,fun i hi ↦ hWitness i (ha ▸ hi)⟩

set_option maxHeartbeats 12000000 in
theorem witnessGridTime_tendsto_and_represents_nearestTieTimes
    {I A : Type*} [Finite I] {l : Filter A} {x : I → ℂ} {X : A → I → ℂ} (hX : Tendsto X l (𝓝 x))
    (t : ℕ → ℝ) (ht : StrictMono t) (m : ℕ) (r : ℝ) (hA : t 0 = 0) (hB : t m = r)
    (w : ℕ → I) (hStrict : ∀ j ≤ m, strictNearestAt x (w j) (t j))
    (hWitness : ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ m, w j = i) :
    let E := witnessGridChangeEdges m w
    let F (a : A) (j : E) := witnessGridTime (X a) w j.val
    Tendsto F l (𝓝 (fun j : E ↦ witnessGridTime x w j.val)) ∧
      ∀ᶠ a in l, nearestTieTimes (X a) ∩ Ioo 0 r = range (F a) ∧ Injective (F a) := by
  intro E F
  constructor
  · apply tendsto_pi_nhds.mpr
    intro j
    have hRe : (x (w (j.val+1))).re ≠ (x (w j.val)).re :=
      re_ne_of_strict_distance_exchange
        (hStrict j.val j.property.1.le (w (j.val+1)) j.property.2.symm)
        (hStrict (j.val+1) j.property.1 (w j.val) j.property.2)
    exact (continuousAt_realBisectorTime hRe).tendsto.comp
      ((tendsto_pi_nhds.mp hX (w j.val)).prodMk_nhds (tendsto_pi_nhds.mp hX (w (j.val+1))))
  · filter_upwards [eventually_valid_segmentWitnessGrid hX t ht.monotone m r hA hB w hStrict hWitness] with a ha
    exact witnessGridTime_represents_nearestTieTimes (X a) t ht m r hA hB w ha.1 ha.2

end NHBandPoisson
