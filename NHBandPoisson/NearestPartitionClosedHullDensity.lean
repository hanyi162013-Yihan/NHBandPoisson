module

public import NHBandPoisson.NearestPartitionClosedHulls

/-! Closed group hulls determine the density up to a null set and
therefore determine the restricted position law on every Borel set. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Classical

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 9700000 in
theorem ae_nearestPartitionDensity_eq_of_closedHulls {I J K : Type*} [Fintype I]
    (a : J → ℂ) (q : J → I) (hA : Bornology.IsBounded (range a))
    (b : K → ℂ) (p : K → I) (hB : Bornology.IsBounded (range b))
    (h : ∀ i, nearestPartitionClosedHull a q i = nearestPartitionClosedHull b p i) :
    nearestPartitionDensity a q =ᵐ[(volume : Measure (I → ℂ))] nearestPartitionDensity b p := by
  have hV : nearestPartitionClosedHullEligible a q = nearestPartitionClosedHullEligible b p := by
    ext z
    simp only [mem_nearestPartitionClosedHullEligible_iff, h]
  have hUnion (z : I → ℂ) : (⋃ j, ball (a j) (dist (z (q j)) (a j))) =
      ⋃ k, ball (b k) (dist (z (p k)) (b k)) := by
    rw [iUnion_partitionBalls_eq_iUnion_nearestCompetitorDiskUnion,
      iUnion_partitionBalls_eq_iUnion_nearestCompetitorDiskUnion]
    congr 1
    funext i
    have hi := h i
    change closure (convexHull ℝ (nearestPartitionCenterSet a q i)) =
      closure (convexHull ℝ (nearestPartitionCenterSet b p i)) at hi
    rw [← nearestCompetitorDiskUnion_closure_convexHull (nearestPartitionCenterSet a q i) (z i),
      hi, nearestCompetitorDiskUnion_closure_convexHull]
  filter_upwards [ae_mem_nearestPartitionEligible_iff_closedHullEligible a q hA,
    ae_mem_nearestPartitionEligible_iff_closedHullEligible b p hB] with z hA' hB'
  rw [← hV] at hB'
  have hEq := hA'.trans hB'.symm
  by_cases he : z ∈ nearestPartitionEligible a q
  · simp [nearestPartitionDensity, he, hEq.mp he, hUnion z]
  · have he' : z ∉ nearestPartitionEligible b p := he ∘ hEq.mpr
    simp [nearestPartitionDensity, he, he']

theorem map_restrict_law_nearestPartitionPositions_eq_of_closedHulls {I J K : Type*}
    [Fintype I] [Countable J] [Countable K]
    (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q) (hA : Bornology.IsBounded (range a))
    (b : K → ℂ) (p : K → I) (t : I → K) (hpt : RightInverse t p) (hB : Bornology.IsBounded (range b))
    (h : ∀ i, nearestPartitionClosedHull a q i = nearestPartitionClosedHull b p i) :
    (law.restrict (nearestPartitionEvent a q r)).map (nearestPartitionPositions a r) =
      (law.restrict (nearestPartitionEvent b p t)).map (nearestPartitionPositions b t) := by
  rw [map_restrict_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters a q r hqr hA,
    map_restrict_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters b p t hpt hB]
  exact withDensity_congr_ae ((ae_nearestPartitionDensity_eq_of_closedHulls a q hA b p hB h).mono
    fun _ hz ↦ congrArg ENNReal.ofReal hz)

end NHBandPoisson.PlanarPoissonSample
