module

public import NHBandPoisson.FiniteSegmentStrictWinner
public import NHBandPoisson.PoissonSegmentTripleTieNull
public import NHBandPoisson.FiniteSegmentDyadicWitnesses
public import NHBandPoisson.FiniteSegmentWitnessGrid
public import NHBandPoisson.PoissonGeometricSegmentSwitchCount

/-! Almost every Poisson segment has a finite dyadic witness grid
showing every winning atom in any complete radial prefix. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 7400000 in
theorem exists_dyadicWitnessGrid_of_uniqueDistances
    {I : Type*} [Finite I] [Nonempty I] (x : I → ℂ) {r : ℝ} (hr : 0 < r)
    (h0 : Injective (fun i ↦ dist (x i) (0 : ℂ)))
    (hR : Injective (fun i ↦ dist (x i) (r : ℂ)))
    (hTriple : NoTripleEqualDistanceOnSegment x r)
    (hGrid : ∀ n j : ℕ, Injective (fun i ↦ dist (x i) (dyadicRealSegmentCenter r n j : ℂ))) :
    ∃ n : ℕ, ∃ w : ℕ → I,
      (∀ j ≤ 2^n, strictNearestAt x (w j) (dyadicRealSegmentCenter r n j)) ∧
      ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ 2^n, w j = i := by
  have hStrict (i : I) (hi : i ∈ segmentWinnerLabels x r) :
      ∃ d ∈ Icc 0 r, strictNearestAt x i d :=
    exists_strictNearestAt_of_mem_segmentWinnerLabels hr h0 hR hTriple i hi
  obtain ⟨n,hn⟩ := (eventually_dyadicRealSegment_strictWitnesses hr hStrict).exists
  have hNode (j : ℕ) : ∃ i : I, strictNearestAt x i (dyadicRealSegmentCenter r n j) := by
    let t := dyadicRealSegmentCenter r n j
    obtain ⟨i,_,hi⟩ := Set.exists_min_image univ (fun i ↦ dist (x i) (t : ℂ))
      finite_univ Set.univ_nonempty
    refine ⟨i,fun k hk ↦ lt_of_le_of_ne (hi k (mem_univ k)) ?_⟩
    exact fun he ↦ hk (((hGrid n j) he).symm)
  choose w hw using hNode
  refine ⟨n,w,fun j _ ↦ hw j,fun i hi ↦ ?_⟩
  obtain ⟨j,hj,h⟩ := hn i hi
  exact ⟨j,hj,strictNearestAt_unique (hw j) h⟩

end NHBandPoisson

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 13000000 in
theorem ae_exists_radialPrefix_witnessGrid {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂law, ∀ m : ℕ, 0 < m →
      (∀ t ∈ Icc 0 r, ∀ j, m ≤ j → dist (radialSpectralPoint p 0) (t : ℂ) <
        dist (radialSpectralPoint p j) (t : ℂ)) →
      let x (i : Fin m) := radialSpectralPoint p i.val
      ∃ n : ℕ, ∃ w : ℕ → Fin m,
        (∀ j ≤ 2^n, strictNearestAt x (w j) (dyadicRealSegmentCenter r n j)) ∧
        ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ 2^n, w j = i := by
  let t := dyadicRealSegmentCenter r
  have hGrid : ∀ᵐ p ∂law, ∀ n j : ℕ,
      Injective (fun k ↦ dist (radialSpectralPoint p k) (t n j : ℂ)) :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ ae_distinct_radialSpectralPoint_distances _
  filter_upwards [hGrid,ae_distinct_radialSpectralPoint_distances 0,
    ae_distinct_radialSpectralPoint_distances (r : ℂ),
    ae_no_tripleEqualDistance_on_segment r] with p hGrid h0 hR hTriple
  intro m hm _ x
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hTriple' : NoTripleEqualDistanceOnSegment x r := by
    intro i j k hij hik hjk
    exact hTriple i.val j.val k.val (Fin.val_injective.ne hij) (Fin.val_injective.ne hik) (Fin.val_injective.ne hjk)
  exact exists_dyadicWitnessGrid_of_uniqueDistances x hr (h0.comp Fin.val_injective) (hR.comp Fin.val_injective)
    hTriple' (fun n j ↦ (hGrid n j).comp Fin.val_injective)

theorem ae_exists_radialPrefix_witnessGrid_with_normGap {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂law, ∃ m : ℕ, 0 < m ∧
      (∀ j, m ≤ j → ‖radialSpectralPoint p 0‖+2*r < ‖radialSpectralPoint p j‖) ∧
      let x (i : Fin m) := radialSpectralPoint p i.val
      ∃ n : ℕ, ∃ w : ℕ → Fin m,
        (∀ j ≤ 2^n, strictNearestAt x (w j) (dyadicRealSegmentCenter r n j)) ∧
        ∀ i ∈ segmentWinnerLabels x r, ∃ j ≤ 2^n, w j = i := by
  filter_upwards [ae_exists_radialPrefix_norm_far r,ae_exists_radialPrefix_witnessGrid hr]
    with p ⟨m,hm,hTail⟩ hGrid
  exact ⟨m,hm,hTail,hGrid m hm (fun _ ht j hj ↦ dist_lt_of_norm_gap_on_segment ht (hTail j hj))⟩

end NHBandPoisson.PlanarPoissonSample
