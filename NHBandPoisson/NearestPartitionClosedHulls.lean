module

public import NHBandPoisson.NearestCompactPreferenceBoundary
public import NHBandPoisson.NearestPartitionPairProjection
public import Mathlib.Analysis.Normed.Module.Convex

/-! For bounded centers in finitely many groups, the partition
probability is positive exactly when all closed hulls fit strictly
inside their assigned Voronoi cells for some tuple of positions. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Classical

namespace NHBandPoisson.PlanarPoissonSample

def nearestPartitionClosedHull {I J : Type*} (a : J → ℂ) (q : J → I) (i : I) : Set ℂ :=
  closure (convexHull ℝ (nearestPartitionCenterSet a q i))

theorem isCompact_nearestPartitionClosedHull {I J : Type*} (a : J → ℂ) (q : J → I)
    (hA : Bornology.IsBounded (range a)) (i : I) :
    IsCompact (nearestPartitionClosedHull a q i) :=
  isCompact_of_isClosed_isBounded isClosed_closure
    ((isBounded_convexHull.mpr (hA.subset (image_subset_range _ _))).closure)

def nearestPartitionClosedHullEligible {I J : Type*} (a : J → ℂ) (q : J → I) : Set (I → ℂ) :=
  ⋂ i, ⋂ k : {k : I // k ≠ i},
    (fun z ↦ (z i, z k.val)) ⁻¹' strictCompactPreference (nearestPartitionClosedHull a q i)

theorem isOpen_nearestPartitionClosedHullEligible {I J : Type*} [Finite I]
    (a : J → ℂ) (q : J → I) (hA : Bornology.IsBounded (range a)) :
    IsOpen (nearestPartitionClosedHullEligible a q) := by
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun k ↦
    (isOpen_strictCompactPreference (isCompact_nearestPartitionClosedHull a q hA i)).preimage
      ((continuous_apply i).prodMk (continuous_apply k.val))

theorem mem_nearestPartitionClosedHullEligible_iff {I J : Type*} (a : J → ℂ) (q : J → I) (z : I → ℂ) :
    z ∈ nearestPartitionClosedHullEligible a q ↔
      ∀ i k, k ≠ i → (z i, z k) ∈ strictCompactPreference (nearestPartitionClosedHull a q i) := by
  simp only [nearestPartitionClosedHullEligible, mem_iInter, mem_preimage]
  exact ⟨fun h i k hk ↦ h i ⟨k, hk⟩, fun h i k ↦ h i k.val k.property⟩

set_option maxHeartbeats 8500000 in
theorem ae_mem_nearestPartitionEligible_iff_closedHullEligible {I J : Type*} [Fintype I]
    (a : J → ℂ) (q : J → I) (hA : Bornology.IsBounded (range a)) :
    ∀ᵐ z ∂(volume : Measure (I → ℂ)),
      z ∈ nearestPartitionEligible a q ↔ z ∈ nearestPartitionClosedHullEligible a q := by
  let K := nearestPartitionClosedHull a q
  have hAvoid : ∀ᵐ z ∂(volume : Measure (I → ℂ)), ∀ i k, k ≠ i →
      (z i, z k) ∉ weakCompactPreference (K i) \ strictCompactPreference (K i) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro k
    by_cases hk : k ≠ i
    · have hQ : QuasiMeasurePreserving (fun z : I → ℂ ↦ (z i, z k))
          (volume : Measure (I → ℂ)) (volume : Measure (ℂ × ℂ)) := by
        rw [volume_pi, Measure.volume_eq_prod]
        exact quasiMeasurePreserving_pair_pi volume (Ne.symm hk)
      have hN : ∀ᵐ p ∂(volume : Measure (ℂ × ℂ)),
          p ∉ weakCompactPreference (K i) \ strictCompactPreference (K i) := by
        rw [ae_iff]
        simp only [not_not]
        change volume (weakCompactPreference (K i) \ strictCompactPreference (K i)) = 0
        exact volume_weakCompactPreference_sdiff_strict_eq_zero (isCompact_nearestPartitionClosedHull a q hA i)
      exact (hQ.ae hN).mono fun _ hz _ ↦ hz
    · exact ae_of_all _ fun _ h ↦ (hk h).elim
  filter_upwards [hAvoid] with z hz
  rw [mem_nearestPartitionClosedHullEligible_iff]
  constructor
  · intro he i k hki
    have hSub := (mem_nearestPartitionEligible_iff_convexHull a q z).mp he i k hki
    have hWeak : (z i, z k) ∈ weakCompactPreference (K i) := by
      apply closure_minimal _ (isClosed_noncompetingCenters (z i) (z k))
      exact hSub.trans (fun c hc ↦ (show dist (z i) c < dist (z k) c from hc).le)
    by_contra h
    exact hz i k hki ⟨hWeak, h⟩
  · intro h j k hki
    apply h (q j) k hki (a j)
    exact subset_closure (subset_convexHull ℝ _ ⟨j, mem_singleton (q j), rfl⟩)

set_option maxHeartbeats 9600000 in
theorem real_nearestPartitionEvent_pos_iff_closedHullEligible {I J : Type*} [Fintype I] [Countable J]
    (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q) (hA : Bornology.IsBounded (range a)) :
    0 < law.real (nearestPartitionEvent a q r) ↔ (nearestPartitionClosedHullEligible a q).Nonempty := by
  let V := nearestPartitionClosedHullEligible a q
  let g := V.indicator (fun z : I → ℂ ↦ Real.exp (-volume.real (⋃ j, ball (a j) (dist (z (q j)) (a j)))))
  have hEq : nearestPartitionDensity a q =ᵐ[(volume : Measure (I → ℂ))] g := by
    filter_upwards [ae_mem_nearestPartitionEligible_iff_closedHullEligible a q hA] with z hz
    by_cases he : z ∈ nearestPartitionEligible a q
    · rw [nearestPartitionDensity, indicator_of_mem he, show g z = _ from indicator_of_mem (hz.mp he) _]
    · rw [nearestPartitionDensity, indicator_of_notMem he, show g z = 0 from indicator_of_notMem (he ∘ hz.mpr) _]
  have hInt : Integrable g (volume : Measure (I → ℂ)) :=
    (integrable_nearestPartitionDensity_of_boundedCenters a q r hqr hA).congr hEq
  have h₀ : 0 ≤ g := by
    intro z
    by_cases hz : z ∈ V
    · rw [show g z = _ from indicator_of_mem hz _]
      exact Real.exp_nonneg _
    · rw [show g z = 0 from indicator_of_notMem hz _]
      exact le_rfl
  have hSupp : support g = V := by
    ext z
    by_cases hz : z ∈ V <;> simp [g, hz]
  have hMass : law.real (nearestPartitionEvent a q r) = ∫ z, g z := by
    rw [← integral_congr_ae hEq]
    simpa only [preimage_univ, inter_univ, setIntegral_univ] using
      real_nearestPartition_mem_eq_integral_of_measurable_of_boundedCenters a q r hqr hA MeasurableSet.univ
  rw [hMass, integral_pos_iff_support_of_nonneg h₀ hInt, hSupp]
  refine ⟨fun h ↦ ?_, fun h ↦ (isOpen_nearestPartitionClosedHullEligible a q hA).measure_pos volume h⟩
  by_contra hN
  have hEmpty : V = ∅ := not_nonempty_iff_eq_empty.mp hN
  rw [hEmpty, measure_empty] at h
  exact (lt_irrefl 0) h

end NHBandPoisson.PlanarPoissonSample
