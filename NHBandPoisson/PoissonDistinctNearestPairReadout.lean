module

public import NHBandPoisson.DistinctNearestPairCompetitorSets

/-! The finite eligible-pair count reads the event that the two
different nearest atoms of the entire sample lie in the prescribed set. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Classical

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 11600000 in
theorem competitorFreePairCount_eq_indicator_distinctNearest
    (p : State) (x : FinitePlanarPoisson.State) (a b : ℂ) (B : Set (ℂ × ℂ)) (D : Set ℂ)
    (hBD : B ⊆ D ×ˢ D)
    (hGuard : ∀ z ∈ B, Prod.mk z ⁻¹' distinctNearestPairForbidden a b ⊆ D)
    (hI : Injective (radialSpectralPoint p))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hR : (FinitePlanarPoisson.configuration x).measure = (atoms p).restrict D)
    (hIa : Injective (fun j ↦ dist (radialSpectralPoint p j) a))
    (hTa : Tendsto (fun j ↦ dist (radialSpectralPoint p j) a) atTop atTop)
    (hIb : Injective (fun j ↦ dist (radialSpectralPoint p j) b))
    (hTb : Tendsto (fun j ↦ dist (radialSpectralPoint p j) b) atTop atTop) :
    FinitePlanarPoisson.competitorFreePairCount (B ∩ distinctNearestPairEligible a b) (distinctNearestPairForbidden a b) x =
      (distinctNearestPairEvent a b ∩ nearestPairAt a b ⁻¹' B).indicator (1 : State → ℝ) p := by
  let v (i : Fin x.1) := x.2 i.val
  let z := nearestAtomAt a p
  let w := nearestAtomAt b p
  let E : Prop := p ∈ distinctNearestPairEvent a b ∩ nearestPairAt a b ⁻¹' B
  let G := distinctNearestPairForbidden a b
  have hSimple := finiteActiveLabels_of_restrictedConfiguration p x D hI hA hR
  have hV (i : Fin x.1) : v i ∈ range (radialSpectralPoint p) ∩ D := by
    rw [← hSimple.2]
    exact mem_range_self i
  have hN (c : ℂ) : nearestAtomAt c p ∈ range (radialSpectralPoint p) := by
    rw [nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  have hMin (c : ℂ) (hIc : Injective (fun j ↦ dist (radialSpectralPoint p j) c))
      (hTc : Tendsto (fun j ↦ dist (radialSpectralPoint p j) c) atTop atTop)
      (u : ℂ) (hu : u ∈ range (radialSpectralPoint p)) (hne : nearestAtomAt c p ≠ u) :
      dist (nearestAtomAt c p) c < dist u c := by
    obtain ⟨k, rfl⟩ := hu
    exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint c p hIc hTc k hne
  have hCandidate (i j : Fin x.1) :
      ((v i, v j) ∈ B ∩ distinctNearestPairEligible a b ∧ ∀ k, ((v i, v j), v k) ∉ G) ↔
        v i = z ∧ v j = w ∧ E := by
    constructor
    · intro h
      have hJ (c u : ℂ) (hu : u ∈ range (radialSpectralPoint p))
          (hIc : Injective (fun j ↦ dist (radialSpectralPoint p j) c))
          (hTc : Tendsto (fun j ↦ dist (radialSpectralPoint p j) c) atTop atTop)
          (hForb : ∀ q : ℂ, dist q c < dist u c → ((v i, v j), q) ∈ G) :
          u = nearestAtomAt c p := by
        by_contra hn
        have hNear := hMin c hIc hTc u hu (Ne.symm hn)
        have hForbidden := hForb _ hNear
        have hD : nearestAtomAt c p ∈ D := hGuard _ h.1.1 hForbidden
        have hRange : nearestAtomAt c p ∈ range v := by
          rw [hSimple.2]
          exact ⟨hN c, hD⟩
        obtain ⟨k, hk⟩ := hRange
        exact h.2 k (hk.symm ▸ hForbidden)
      have hi : v i = z := hJ a (v i) (hV i).1 hIa hTa (fun _ hq ↦ Or.inl hq)
      have hj : v j = w := hJ b (v j) (hV j).1 hIb hTb (fun _ hq ↦ Or.inr hq)
      refine ⟨hi, hj, ?_⟩
      have hLt : dist (v i) a < dist (v j) a := h.1.2.1
      have hMem : (v i, v j) ∈ B := h.1.1
      rw [hi, hj] at hLt hMem
      exact ⟨fun he ↦ hLt.ne (congrArg (fun u ↦ dist u a) he), hMem⟩
    · rintro ⟨hi, hj, hE⟩
      have hNe : z ≠ w := hE.1
      have hB : (z, w) ∈ B := hE.2
      have hEligible : (z, w) ∈ distinctNearestPairEligible a b :=
        ⟨hMin a hIa hTa w (hN b) hNe, hMin b hIb hTb z (hN a) (Ne.symm hNe)⟩
      refine ⟨⟨by rw [hi, hj]; exact hB, by rw [hi, hj]; exact hEligible⟩, fun k hk ↦ ?_⟩
      change dist (v k) a < dist (v i) a ∨ dist (v k) b < dist (v j) b at hk
      rw [hi, hj] at hk
      rcases hk with hk | hk
      · have hne : z ≠ v k := fun he ↦ hk.ne (congrArg (fun u ↦ dist u a) he.symm)
        exact (hMin a hIa hTa (v k) (hV k).1 hne).not_gt hk
      · have hne : w ≠ v k := fun he ↦ hk.ne (congrArg (fun u ↦ dist u b) he.symm)
        exact (hMin b hIb hTb (v k) (hV k).1 hne).not_gt hk
  have hExists (hE : E) : ∃ i j : Fin x.1, v i = z ∧ v j = w ∧ j ≠ i := by
    have hB : (z, w) ∈ B := hE.2
    have hD := hBD hB
    have hi : z ∈ range v := by rw [hSimple.2]; exact ⟨hN a, hD.1⟩
    have hj : w ∈ range v := by rw [hSimple.2]; exact ⟨hN b, hD.2⟩
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    exact ⟨i, j, hi, hj, fun he ↦ hE.1 (hi.symm.trans ((congrArg v he.symm).trans hj))⟩
  have hIndicator : (distinctNearestPairEvent a b ∩ nearestPairAt a b ⁻¹' B).indicator (1 : State → ℝ) p =
      if E then 1 else 0 := by
    by_cases he : E
    · rw [indicator_of_mem he, ite_eq_left he]
      rfl
    · rw [indicator_of_notMem he, ite_eq_right he]
  rw [hIndicator]
  rcases x with ⟨n, u⟩
  rcases n with _ | _ | n
  · have hNo : ¬ E := fun h ↦ (hExists h).elim (fun i _ ↦ Fin.elim0 i)
    change (0 : ℝ) = if E then 1 else 0
    rw [ite_eq_right hNo]
  · have hNo : ¬ E := by
      intro h
      obtain ⟨i, j, _, _, hne⟩ := hExists h
      exact hne (@Subsingleton.elim (Fin 1) inferInstance j i)
    change (0 : ℝ) = if E then 1 else 0
    rw [ite_eq_right hNo]
  · change (∑ i : Fin (n + 2), ∑ j : Fin (n + 1), iidPairExclusionTerm
      ((B ∩ distinctNearestPairEligible a b).indicator 1) (Gᶜ.indicator 1) i j v) =
      if E then 1 else 0
    have hTerm (i : Fin (n + 2)) (j : Fin (n + 1)) :
        iidPairExclusionTerm ((B ∩ distinctNearestPairEligible a b).indicator 1)
          (Gᶜ.indicator 1) i j v =
        if v i = z ∧ v (i.succAbove j) = w ∧ E then (1 : ℝ) else 0 := by
      rw [show G = distinctNearestPairForbidden a b from rfl,
        iidPairExclusionTerm_distinctNearestPairForbidden_eq]
      exact if_congr (hCandidate i (i.succAbove j)) rfl rfl
    simp_rw [hTerm]
    by_cases hE : E
    · obtain ⟨i, t, hi, ht, hne⟩ := hExists hE
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      have hI₁ (k : Fin (n + 2)) : v k = z ↔ k = i := by rw [← hi]; exact hSimple.1.eq_iff
      have hI₂ (l : Fin (n + 1)) : v (i.succAbove l) = w ↔ l = j := by
        rw [← ht, ← hj]
        exact hSimple.1.eq_iff.trans (Fin.succAbove_right_injective (p := i)).eq_iff
      rw [ite_eq_left hE, Finset.sum_eq_single i]
      · simp [hE, hI₁, hI₂]
      · intro k _ hk
        have hNk : v k ≠ z := fun he ↦ hk ((hI₁ k).mp he)
        simp [hNk]
      · simp
    · simp [hE]

end NHBandPoisson.PlanarPoissonSample
