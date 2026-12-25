module

public import NHBandPoisson.PoissonNearestPartitionLaw
public import NHBandPoisson.SharedNearestClosedConvexHull

/-! The eligible tuples and the competitor disk union are determined
by the convex hull of each group's centers. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Metric Set

namespace NHBandPoisson.PlanarPoissonSample

theorem convex_strictNoncompetingCenters (z w : ℂ) : Convex ℝ {c | dist z c < dist w c} := by
  let L := (2 * (w.re - z.re)) • Complex.reCLM.toLinearMap + (2 * (w.im - z.im)) • Complex.imCLM.toLinearMap
  have hEq : {c | dist z c < dist w c} = L ⁻¹' Iio (‖w‖^2 - ‖z‖^2) := by
    ext c
    change dist z c < dist w c ↔
      2 * (w.re - z.re) * c.re + 2 * (w.im - z.im) * c.im < ‖w‖^2 - ‖z‖^2
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
    constructor <;> intro h <;> linarith only [h, sq_dist_difference_complex z w c]
  rw [hEq]
  exact (convex_Iio _).linear_preimage L

def nearestPartitionCenterSet {I J : Type*} (a : J → ℂ) (q : J → I) (i : I) : Set ℂ :=
  a '' q ⁻¹' {i}

theorem mem_nearestPartitionEligible_iff_convexHull {I J : Type*} (a : J → ℂ) (q : J → I)
    (z : I → ℂ) :
    z ∈ nearestPartitionEligible a q ↔
      ∀ i k, k ≠ i → convexHull ℝ (nearestPartitionCenterSet a q i) ⊆
        {c | dist (z i) c < dist (z k) c} := by
  constructor
  · intro h i k hk
    apply convexHull_min _ (convex_strictNoncompetingCenters (z i) (z k))
    rintro c ⟨j, hj, rfl⟩
    have hEq : q j = i := mem_singleton_iff.mp hj
    subst i
    exact h j k hk
  · intro h j k hk
    have hCenter : a j ∈ nearestPartitionCenterSet a q (q j) := ⟨j, mem_singleton (q j), rfl⟩
    exact h (q j) k hk (subset_convexHull ℝ _ hCenter)

theorem disjoint_convexHull_nearestPartitionCenterSet_of_memEligible {I J : Type*}
    (a : J → ℂ) (q : J → I) {z : I → ℂ} (hz : z ∈ nearestPartitionEligible a q) {i k : I} (h : i ≠ k) :
    Disjoint (convexHull ℝ (nearestPartitionCenterSet a q i)) (convexHull ℝ (nearestPartitionCenterSet a q k)) := by
  have hSub := (mem_nearestPartitionEligible_iff_convexHull a q z).mp hz
  refine disjoint_left.mpr fun c hi hk ↦ ?_
  have h₁ : dist (z i) c < dist (z k) c := hSub i k h.symm hi
  have h₂ : dist (z k) c < dist (z i) c := hSub k i h hk
  exact h₁.not_gt h₂

theorem iUnion_partitionBalls_eq_iUnion_nearestCompetitorDiskUnion {I J : Type*}
    (a : J → ℂ) (q : J → I) (z : I → ℂ) :
    (⋃ j, ball (a j) (dist (z (q j)) (a j))) =
      ⋃ i, nearestCompetitorDiskUnion (nearestPartitionCenterSet a q i) (z i) := by
  ext w
  simp only [nearestCompetitorDiskUnion, mem_iUnion, mem_ball, exists_prop]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨q j, a j, ⟨j, mem_singleton (q j), rfl⟩, hj⟩
  · rintro ⟨i, _, ⟨j, hj, rfl⟩, hw⟩
    have hEq : q j = i := mem_singleton_iff.mp hj
    exact ⟨j, hEq.symm ▸ hw⟩

theorem nearestPartitionDensity_eq_of_convexHull {I J K : Type*} (a : J → ℂ) (q : J → I)
    (b : K → ℂ) (r : K → I)
    (h : ∀ i, convexHull ℝ (nearestPartitionCenterSet a q i) =
      convexHull ℝ (nearestPartitionCenterSet b r i)) :
    nearestPartitionDensity a q = nearestPartitionDensity b r := by
  have hE : nearestPartitionEligible a q = nearestPartitionEligible b r := by
    ext z
    simp only [mem_nearestPartitionEligible_iff_convexHull, h]
  have hUnion (z : I → ℂ) : (⋃ j, ball (a j) (dist (z (q j)) (a j))) =
      ⋃ k, ball (b k) (dist (z (r k)) (b k)) := by
    rw [iUnion_partitionBalls_eq_iUnion_nearestCompetitorDiskUnion,
      iUnion_partitionBalls_eq_iUnion_nearestCompetitorDiskUnion]
    congr 1
    funext i
    rw [← nearestCompetitorDiskUnion_closure_convexHull (nearestPartitionCenterSet a q i) (z i),
      h i, nearestCompetitorDiskUnion_closure_convexHull]
  simp only [nearestPartitionDensity, hE, hUnion]

theorem real_nearestPartition_mem_eq_of_convexHull {I J K : Type*} [Fintype I] [Finite J] [Finite K]
    (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q)
    (b : K → ℂ) (p : K → I) (t : I → K) (hpt : RightInverse t p)
    (h : ∀ i, convexHull ℝ (nearestPartitionCenterSet a q i) =
      convexHull ℝ (nearestPartitionCenterSet b p i)) {B : Set (I → ℂ)} (hB : MeasurableSet B) :
    law.real (nearestPartitionEvent a q r ∩ nearestPartitionPositions a r ⁻¹' B) =
      law.real (nearestPartitionEvent b p t ∩ nearestPartitionPositions b t ⁻¹' B) := by
  rw [real_nearestPartition_mem_eq_integral_of_measurable a q r hqr hB,
    real_nearestPartition_mem_eq_integral_of_measurable b p t hpt hB,
    nearestPartitionDensity_eq_of_convexHull a q b p h]

end NHBandPoisson.PlanarPoissonSample
