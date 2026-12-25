module

public import NHBandPoisson.FinitePoissonTupleExclusionFormula
public import NHBandPoisson.PoissonSharedNearestFamilyReadout

/-! A grouping of centers specifies which nearest locations coincide.
Each group's candidate must beat the other candidates at every center
in that group. Its competitor disks must be empty of other atoms. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped Classical

namespace NHBandPoisson

theorem iidTupleExclusionTerm_indicator_noCompetitor_eq
    {X : Type*} [MeasurableSpace X] {I T : Type*} [Fintype I] [Fintype T]
    (A : Set (I → X)) (G : Set ((I → X) × X)) (hSelf : ∀ z ∈ A, ∀ i, (z, z i) ∉ G)
    (e : I ↪ T) (x : T → X) :
    iidTupleExclusionTerm (A.indicator 1) (Gᶜ.indicator 1) e x =
      if (x ∘ e) ∈ A ∧ ∀ j, (x ∘ e, x j) ∉ G then (1 : ℝ) else 0 := by
  let z := x ∘ e
  change A.indicator (1 : (I → X) → ℝ) z *
    (∏ j : {j : T // j ∉ range e}, Gᶜ.indicator (1 : ((I → X) × X) → ℝ) (z, x j.val)) =
    if z ∈ A ∧ ∀ j, (z, x j) ∉ G then 1 else 0
  by_cases hA : z ∈ A
  · have hAll : (∀ j : {j : T // j ∉ range e}, (z, x j.val) ∉ G) ↔ ∀ j, (z, x j) ∉ G := by
      refine ⟨fun h j ↦ ?_, fun h j ↦ h j.val⟩
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        exact hSelf z hA i
      · exact h ⟨j, hj⟩
    rw [indicator_of_mem hA, Pi.one_apply, one_mul]
    by_cases h : ∀ j : {j : T // j ∉ range e}, (z, x j.val) ∉ G
    · rw [ite_eq_left ⟨hA, hAll.mp h⟩]
      exact Finset.prod_eq_one fun j _ ↦ indicator_of_mem (h j) _
    · rw [ite_eq_right (fun hE ↦ h (hAll.mpr hE.2))]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem (not_not.mpr hj) _)
  · rw [indicator_of_notMem hA, zero_mul, ite_eq_right (fun h ↦ hA h.1)]

namespace PlanarPoissonSample

variable {I J : Type*}

def nearestPartitionEligible (a : J → ℂ) (q : J → I) : Set (I → ℂ) :=
  {z | ∀ j i, i ≠ q j → dist (z (q j)) (a j) < dist (z i) (a j)}

def nearestPartitionForbidden (a : J → ℂ) (q : J → I) : Set ((I → ℂ) × ℂ) :=
  {zw | ∃ j, dist zw.2 (a j) < dist (zw.1 (q j)) (a j)}

theorem nearestPartitionEligible_eq_iInter (a : J → ℂ) (q : J → I) :
    nearestPartitionEligible a q =
      ⋂ j, ⋂ i : {i : I // i ≠ q j}, {z : I → ℂ | dist (z (q j)) (a j) < dist (z i.val) (a j)} := by
  ext z
  simp only [nearestPartitionEligible, mem_iInter, mem_ofPred_eq]
  exact ⟨fun h j i ↦ h j i.val i.property, fun h j i hi ↦ h j ⟨i, hi⟩⟩

theorem isOpen_nearestPartitionEligible [Finite I] [Finite J] (a : J → ℂ) (q : J → I) :
    IsOpen (nearestPartitionEligible a q) := by
  rw [nearestPartitionEligible_eq_iInter]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((continuous_apply (q j)).dist continuous_const) ((continuous_apply i.val).dist continuous_const)

theorem measurableSet_nearestPartitionEligible [Countable I] [Countable J] (a : J → ℂ) (q : J → I) :
    MeasurableSet (nearestPartitionEligible a q) := by
  rw [nearestPartitionEligible_eq_iInter]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun i ↦
    measurableSet_lt ((measurable_pi_apply (q j)).dist measurable_const)
      ((measurable_pi_apply i.val).dist measurable_const)

theorem isOpen_nearestPartitionForbidden (a : J → ℂ) (q : J → I) :
    IsOpen (nearestPartitionForbidden a q) := by
  unfold nearestPartitionForbidden
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro j
  exact isOpen_lt (continuous_snd.dist continuous_const)
    (((continuous_apply (q j)).comp continuous_fst).dist continuous_const)

theorem nearestPartitionForbidden_section (a : J → ℂ) (q : J → I) (z : I → ℂ) :
    Prod.mk z ⁻¹' nearestPartitionForbidden a q = ⋃ j, ball (a j) (dist (z (q j)) (a j)) := by
  ext w
  simp only [nearestPartitionForbidden, mem_preimage, mem_ofPred_eq, mem_iUnion, mem_ball]

theorem candidate_notMem_nearestPartitionForbidden (a : J → ℂ) (q : J → I)
    {z : I → ℂ} (hz : z ∈ nearestPartitionEligible a q) (i : I) :
    (z, z i) ∉ nearestPartitionForbidden a q := by
  rintro ⟨j, hj⟩
  by_cases h : i = q j
  · exact (lt_irrefl _ : ¬ dist (z i) (a j) < dist (z i) (a j)) (h ▸ hj)
  · exact (hz j i h).not_gt hj

def nearestPartitionPositions (a : J → ℂ) (r : I → J) (p : State) (i : I) : ℂ :=
  nearestAtomAt (a (r i)) p

theorem measurable_nearestPartitionPositions (a : J → ℂ) (r : I → J) :
    Measurable (nearestPartitionPositions a r) :=
  measurable_pi_iff.mpr fun i ↦ measurable_nearestAtomAt (a (r i))

def nearestPartitionEvent (a : J → ℂ) (q : J → I) (r : I → J) : Set State :=
  {p | Injective (nearestPartitionPositions a r p) ∧
    ∀ j, nearestAtomAt (a j) p = nearestPartitionPositions a r p (q j)}

theorem measurableSet_nearestPartitionEvent [Countable I] [Countable J]
    (a : J → ℂ) (q : J → I) (r : I → J) :
    MeasurableSet (nearestPartitionEvent a q r) := by
  let F := nearestPartitionPositions a r
  have hF i : Measurable (fun p ↦ F p i) := measurable_nearestAtomAt (a (r i))
  apply MeasurableSet.inter
  · change MeasurableSet {p | ∀ i k, F p i = F p k → i = k}
    simp_rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro k
    by_cases h : i = k
    · simp [h]
    · simp only [h, imp_false]
      exact (measurableSet_eq_fun (hF i) (hF k)).compl
  · change MeasurableSet {p | ∀ j, nearestAtomAt (a j) p = F p (q j)}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun (measurable_nearestAtomAt (a j)) (hF (q j))

end PlanarPoissonSample

end NHBandPoisson
