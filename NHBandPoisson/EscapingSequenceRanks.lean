module

public import NHBandPoisson.MeasurableFiniteRanks
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! An escaping sequence with distinct scores has exactly one label of
every rank. The count of smaller labels is a measurable readout. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Classical

namespace NHBandPoisson

def escapingSequenceRank (s : ℕ → ℝ) (i : ℕ) : ℕ :=
  {j | s j < s i}.ncard

theorem measurable_escapingSequenceRank {Ω : Type*} [MeasurableSpace Ω]
    (s : Ω → ℕ → ℝ) (hS : ∀ j, Measurable (fun x ↦ s x j)) (i : ℕ) :
    Measurable (fun x ↦ escapingSequenceRank (s x) i) := by
  apply measurable_ncard.comp
  rw [measurable_set_iff]
  intro j
  apply measurable_to_prop
  rw [preimage_singleton_true]
  change MeasurableSet {x | s x j < s x i}
  exact measurableSet_lt (hS j) (hS i)

theorem finite_escapingSequenceRank_lower {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (i : ℕ) :
    {j | s j < s i}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually_gt_atTop (s i))
  exact (finite_lt_nat N).subset (fun j hj ↦ not_le.mp (fun hj' ↦ (hN j hj').not_gt hj))

theorem escapingSequenceRank_lt_of_lt {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {i j : ℕ} (h : s i < s j) : escapingSequenceRank s i < escapingSequenceRank s j := by
  apply ncard_lt_ncard _ (finite_escapingSequenceRank_lower hs j)
  apply ssubset_iff_subset_ne.mpr
  refine ⟨fun k hk ↦ lt_trans hk h, ?_⟩
  intro he
  have hi : i ∈ {k | s k < s j} := h
  rw [← he] at hi
  exact lt_irrefl (s i) hi

theorem escapingSequenceRank_injective {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (hI : Injective s) : Injective (escapingSequenceRank s) := by
  intro i j h
  rcases lt_trichotomy (s i) (s j) with hlt | he | hgt
  · exact ((escapingSequenceRank_lt_of_lt hs hlt).ne h).elim
  · exact hI he
  · exact ((escapingSequenceRank_lt_of_lt hs hgt).ne h.symm).elim

theorem escapingSequenceRank_eq_finitePrefix (s : ℕ → ℝ) {N : ℕ} (i : Fin N)
    (hTail : ∀ j ≥ N, s i.val ≤ s j) :
    escapingSequenceRank s i.val = finiteStrictRank (fun j : Fin N ↦ s j.val) i := by
  let E := {j : ℕ | s j < s i.val}
  let V := {j : Fin N | s j.val < s i.val}
  let T : E ≃ V :=
    ⟨fun j ↦ ⟨⟨j.val, not_le.mp fun hj ↦ (hTail j hj).not_gt j.property⟩, j.property⟩,
      fun j ↦ ⟨j.val.val, j.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (ncard_congr' T).trans (ncard_eq_toFinset_card' V |>.trans (by
    simp only [finiteStrictRank, Fintype.card_subtype, V, toFinset_ofPred]))

theorem escapingSequenceRank_surjective {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (hI : Injective s) : Surjective (escapingSequenceRank s) := by
  intro q
  let A := Finset.range (q + 1)
  have hA : A.Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero q)
  obtain ⟨j, _, hMax⟩ := Finset.exists_max_image A s hA
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually_gt_atTop (s j))
  let K := max (q + 1) N
  have hK : q + 1 ≤ K := le_max_left _ _
  let f (i : Fin K) := s i.val
  have hf : Injective f := fun i j h ↦ Fin.ext (hI h)
  obtain ⟨i, hi⟩ := exists_finiteStrictRank_eq f hf (q := q) (by simpa using lt_of_lt_of_le (Nat.lt_succ_self q) hK)
  have hiMax : f i ≤ s j := by
    by_contra! h
    let e (l : Fin (q + 1)) : {a : Fin K // f a < f i} :=
      ⟨Fin.castLE hK l, lt_of_le_of_lt (hMax l.val (Finset.mem_range.mpr l.isLt)) h⟩
    have hCard := Fintype.card_le_of_injective e (fun l m hl ↦ Fin.ext (congrArg (fun z ↦ z.val.val) hl))
    rw [Fintype.card_fin, ← show finiteStrictRank f i = Fintype.card {a : Fin K // f a < f i} from rfl, hi] at hCard
    omega
  refine ⟨i.val, (escapingSequenceRank_eq_finitePrefix s i fun k hk ↦ ?_).trans hi⟩
  exact hiMax.trans (hN k ((le_max_right _ _).trans hk)).le

def escapingSequenceRankExists (q : ℕ) : Set (ℕ → ℝ) :=
  {s | ∃ i, escapingSequenceRank s i = q}

theorem measurableSet_escapingSequenceRankExists (q : ℕ) :
    MeasurableSet (escapingSequenceRankExists q) := by
  change MeasurableSet {s : ℕ → ℝ | ∃ i, escapingSequenceRank s i = q}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_eq_fun
    (measurable_escapingSequenceRank id measurable_pi_apply i) measurable_const

def escapingSequenceRankLabel (s : ℕ → ℝ) (q : ℕ) : ℕ :=
  if h : s ∈ escapingSequenceRankExists q then Nat.find h else 0

theorem measurable_escapingSequenceRankLabel (q : ℕ) :
    Measurable (fun s ↦ escapingSequenceRankLabel s q) := by
  let F (s : escapingSequenceRankExists q) := Nat.find s.property
  have hF : Measurable F := by
    apply Measurable.find
      (p := fun i (s : escapingSequenceRankExists q) ↦ escapingSequenceRank s.val i = q)
      (f := fun i _ ↦ i) (fun _ ↦ measurable_const)
    intro i
    exact measurable_subtype_coe (measurableSet_eq_fun
      (measurable_escapingSequenceRank id measurable_pi_apply i) measurable_const)
  exact hF.dite (g := fun _ ↦ 0) measurable_const (measurableSet_escapingSequenceRankExists q)

theorem escapingSequenceRank_rankLabel {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hI : Injective s) (q : ℕ) :
    escapingSequenceRank s (escapingSequenceRankLabel s q) = q := by
  have h : s ∈ escapingSequenceRankExists q := escapingSequenceRank_surjective hs hI q
  rw [escapingSequenceRankLabel, dite_eq_left h]
  exact Nat.find_spec h

end NHBandPoisson
