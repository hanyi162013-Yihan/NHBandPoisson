module

public import NHBandPoisson.NearestPartitionCompetitorSets

/-! On a window containing all candidate competitor disks, the
eligible tuple count reads the prescribed nearest-atom grouping. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Classical

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 13000000 in
theorem competitorFreeTupleCount_eq_indicator_nearestPartition
    {I J : Type*} [Fintype I] (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q)
    (p : State) (x : FinitePlanarPoisson.State) (B : Set (I → ℂ)) (D : Set ℂ)
    (hBD : B ⊆ univ.pi (fun _ ↦ D))
    (hGuard : ∀ z ∈ B, Prod.mk z ⁻¹' nearestPartitionForbidden a q ⊆ D)
    (hI : Injective (radialSpectralPoint p))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hR : (FinitePlanarPoisson.configuration x).measure = (atoms p).restrict D)
    (hId : ∀ j, Injective (fun k ↦ dist (radialSpectralPoint p k) (a j)))
    (hTd : ∀ j, Tendsto (fun k ↦ dist (radialSpectralPoint p k) (a j)) atTop atTop) :
    FinitePlanarPoisson.competitorFreeTupleCount (B ∩ nearestPartitionEligible a q) (nearestPartitionForbidden a q) x =
      (nearestPartitionEvent a q r ∩ nearestPartitionPositions a r ⁻¹' B).indicator (1 : State → ℝ) p := by
  let v (i : Fin x.1) := x.2 i.val
  let Z := nearestPartitionPositions a r p
  let E : Prop := p ∈ nearestPartitionEvent a q r ∩ nearestPartitionPositions a r ⁻¹' B
  let G := nearestPartitionForbidden a q
  let A := B ∩ nearestPartitionEligible a q
  have hS := finiteActiveLabels_of_restrictedConfiguration p x D hI hA hR
  have hV (i : Fin x.1) : v i ∈ range (radialSpectralPoint p) ∩ D := by
    rw [← hS.2]
    exact mem_range_self i
  have hN (j : J) : nearestAtomAt (a j) p ∈ range (radialSpectralPoint p) := by
    rw [nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  have hMin (j : J) (u : ℂ) (hu : u ∈ range (radialSpectralPoint p))
      (hne : nearestAtomAt (a j) p ≠ u) : dist (nearestAtomAt (a j) p) (a j) < dist u (a j) := by
    obtain ⟨k, rfl⟩ := hu
    exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (a j) p (hId j) (hTd j) k hne
  have hCandidate (e : I ↪ Fin x.1) :
      ((v ∘ e) ∈ A ∧ ∀ k, (v ∘ e, v k) ∉ G) ↔ v ∘ e = Z ∧ E := by
    constructor
    · intro h
      have hJ (j : J) : (v ∘ e) (q j) = nearestAtomAt (a j) p := by
        by_contra hn
        have hNear := hMin j _ (hV (e (q j))).1 (Ne.symm hn)
        have hForb : (v ∘ e, nearestAtomAt (a j) p) ∈ G := ⟨j, hNear⟩
        have hD : nearestAtomAt (a j) p ∈ D := hGuard _ h.1.1 hForb
        have hRange : nearestAtomAt (a j) p ∈ range v := by
          rw [hS.2]
          exact ⟨hN j, hD⟩
        obtain ⟨k, hk⟩ := hRange
        exact h.2 k (hk.symm ▸ hForb)
      have hZ : v ∘ e = Z := by
        funext i
        have hi := hJ (r i)
        rwa [hqr i] at hi
      have hInj : Injective Z := hZ ▸ hS.1.comp e.injective
      have hB : v ∘ e ∈ B := h.1.1
      have hZB : Z ∈ B := hZ ▸ hB
      refine ⟨hZ, ⟨hInj, fun j ↦ ?_⟩, hZB⟩
      change nearestAtomAt (a j) p = Z (q j)
      rw [← hZ]
      exact (hJ j).symm
    · rintro ⟨he, hE⟩
      have hEZ (j : J) : nearestAtomAt (a j) p = Z (q j) := hE.1.2 j
      have hEl : Z ∈ nearestPartitionEligible a q := by
        intro j i hi
        rw [← hEZ j]
        exact hMin j (Z i) (hN (r i)) (fun h ↦ hi ((hE.1.1 ((hEZ j).symm.trans h)).symm))
      refine ⟨⟨he.symm ▸ hE.2, he.symm ▸ hEl⟩, ?_⟩
      intro k hk
      rw [he] at hk
      obtain ⟨j, hj⟩ := hk
      change dist (v k) (a j) < dist (Z (q j)) (a j) at hj
      rw [← hEZ j] at hj
      have hne : nearestAtomAt (a j) p ≠ v k := fun h ↦ hj.ne (congrArg (fun u ↦ dist u (a j)) h.symm)
      exact (hMin j (v k) (hV k).1 hne).not_gt hj
  have hTerm (e : I ↪ Fin x.1) :
      iidTupleExclusionTerm (A.indicator 1) (Gᶜ.indicator 1) e v =
        if v ∘ e = Z ∧ E then (1 : ℝ) else 0 := by
    have hT := iidTupleExclusionTerm_indicator_noCompetitor_eq A G (fun z hz i ↦
      candidate_notMem_nearestPartitionForbidden a q hz.2 i) e v
    by_cases h : v ∘ e = Z ∧ E
    · rw [ite_eq_left h, hT, ite_eq_left ((hCandidate e).mpr h)]
    · rw [ite_eq_right h, hT, ite_eq_right (fun hc ↦ h ((hCandidate e).mp hc))]
  change (∑ e : I ↪ Fin x.1, iidTupleExclusionTerm (A.indicator 1) (Gᶜ.indicator 1) e v) = _
  simp_rw [hTerm]
  by_cases hE : E
  · have hD (i : I) : Z i ∈ D := mem_pi.mp (hBD hE.2) i (mem_univ i)
    have hRange (i : I) : ∃ k, v k = Z i := by
      have h : Z i ∈ range v := by rw [hS.2]; exact ⟨hN (r i), hD i⟩
      exact h
    choose t ht using hRange
    let e : I ↪ Fin x.1 := ⟨t, fun i j h ↦ hE.1.1 ((ht i).symm.trans ((congrArg v h).trans (ht j)))⟩
    have he : v ∘ e = Z := funext ht
    have hOnly (f : I ↪ Fin x.1) : v ∘ f = Z ↔ f = e := by
      refine ⟨fun hf ↦ ?_, fun hf ↦ hf.symm ▸ he⟩
      exact Function.Embedding.ext fun i ↦ hS.1 (congrFun (hf.trans he.symm) i)
    rw [indicator_of_mem hE]
    simp [hE, hOnly]
  · rw [indicator_of_notMem hE]
    simp [hE]

end NHBandPoisson.PlanarPoissonSample
