module

public import NHBandPoisson.PoissonIIDCountVector
public import NHBandPoisson.PlanarPoissonBorelWindowCounts

/-! Counts on overlapping measurable sets are sums of the counts
on the disjoint cells of constant set membership. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal NNReal BigOperators

namespace NHBandPoisson

open PlanarPoissonSample (WindowMembershipPatterns windowCountsOfMembershipCounts)

variable {X I : Type*} [Fintype I]

def membershipCell (D : I → Set X) (J : WindowMembershipPatterns I) : Set X :=
  {x | ∀ i, x ∈ D i ↔ i ∈ J.val}

theorem membershipCell_subset_of_mem (D : I → Set X) (J : WindowMembershipPatterns I) {i : I} (hi : i ∈ J.val) :
    membershipCell D J ⊆ D i :=
  fun _ hx ↦ (hx i).mpr hi

theorem measurableSet_membershipCell [MeasurableSpace X] {D : I → Set X}
    (hD : ∀ i, MeasurableSet (D i)) (J : WindowMembershipPatterns I) :
    MeasurableSet (membershipCell D J) := by
  rw [show membershipCell D J = ⋂ i, {x | x ∈ D i ↔ i ∈ J.val} by ext x; simp [membershipCell]]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ J.val
  · simpa only [hi, iff_true, Set.setOf_mem_eq] using hD i
  · rw [show {x | x ∈ D i ↔ i ∈ J.val} = (D i)ᶜ by ext x; simp [hi]]
    exact (hD i).compl

theorem pairwise_disjoint_membershipCell (D : I → Set X) :
    Pairwise (fun J K : WindowMembershipPatterns I ↦ Disjoint (membershipCell D J) (membershipCell D K)) := by
  intro J K hJK
  apply disjoint_left.mpr
  intro x hxJ hxK
  apply hJK
  apply Subtype.ext
  exact Finset.ext fun i ↦ (hxJ i).symm.trans (hxK i)

theorem iUnion_membershipCell_eq (D : I → Set X) (i : I) :
    (⋃ J : WindowMembershipPatterns I, ⋃ (_ : i ∈ J.val), membershipCell D J) = D i := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, hJ⟩ := mem_iUnion.mp hx
    obtain ⟨hi, hMem⟩ := mem_iUnion.mp hJ
    exact membershipCell_subset_of_mem D J hi hMem
  · intro hx
    let J : Finset I := Finset.univ.filter (fun j ↦ x ∈ D j)
    have hJ (j : I) : j ∈ J ↔ x ∈ D j := by simp [J]
    let K : WindowMembershipPatterns I := ⟨J, ⟨i, (hJ i).mpr hx⟩⟩
    exact mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨(hJ i).mpr hx, fun j ↦ (hJ j).symm⟩⟩

variable [MeasurableSpace X]

theorem poissonIIDNatWindowCount_eq_membership (p : PoissonIIDSample X) {D : I → Set X}
    (hD : ∀ i, MeasurableSet (D i)) (i : I) :
    poissonIIDNatWindowCount (D i) p =
      windowCountsOfMembershipCounts (fun J ↦ poissonIIDNatWindowCount (membershipCell D J) p) i := by
  let μ := ∑ j ∈ Finset.range p.1, Measure.dirac (p.2 j)
  let T := Finset.univ.filter (fun J : WindowMembershipPatterns I ↦ i ∈ J.val)
  have hRead {B : Set X} (hB : MeasurableSet B) :
      (poissonIIDNatWindowCount B p : ℝ≥0∞) = μ B := by
    rw [poissonIIDNatWindowCount_toENNReal, poissonIIDWindowCount, Measure.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (Measure.dirac_apply' _ hB).symm
  have hU : (⋃ J ∈ T, membershipCell D J) = D i := by
    simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using iUnion_membershipCell_eq D i
  have hM : μ (D i) = ∑ J ∈ T, μ (membershipCell D J) := by
    rw [← hU, measure_biUnion_finset ((pairwise_disjoint_membershipCell D).set_pairwise _)
      (fun J _ ↦ measurableSet_membershipCell hD J)]
  have he : (poissonIIDNatWindowCount (D i) p : ℝ≥0∞) =
      ((∑ J ∈ T, poissonIIDNatWindowCount (membershipCell D J) p : ℕ) : ℝ≥0∞) := by
    rw [hRead (hD i), hM, Nat.cast_sum]
    exact Finset.sum_congr rfl fun J _ ↦ (hRead (measurableSet_membershipCell hD J)).symm
  exact_mod_cast he

theorem poissonIIDCountVectorLaw_eq_map_membership (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {D : I → Set X} (hD : ∀ i, MeasurableSet (D i)) :
    poissonIIDCountVectorLaw r ν D =
      (poissonIIDCountVectorLaw r ν (membershipCell D)).map windowCountsOfMembershipCounts := by
  unfold poissonIIDCountVectorLaw
  rw [Measure.map_map Measurable.of_discrete
    (Measurable.of_eval fun J ↦ measurable_poissonIIDNatWindowCount (measurableSet_membershipCell hD J))]
  congr 1
  funext p i
  exact poissonIIDNatWindowCount_eq_membership p hD i

end NHBandPoisson
