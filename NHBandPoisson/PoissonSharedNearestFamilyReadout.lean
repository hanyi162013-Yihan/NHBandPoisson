module

public import NHBandPoisson.PoissonExclusionWindowTransfer
public import NHBandPoisson.PoissonNearestAtomDistanceMonotonicity

/-! For a finite family of centers, sharing one nearest atom is
equivalent to excluding competitors in every candidate disk. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Classical

namespace NHBandPoisson.PlanarPoissonSample

def sharedNearestFamilyForbidden {I : Type*} (c : I → ℂ) : Set (ℂ × ℂ) :=
  {zw | ∃ i, dist zw.2 (c i) < dist zw.1 (c i)}

theorem measurableSet_sharedNearestFamilyForbidden {I : Type*} (c : I → ℂ) :
    MeasurableSet (sharedNearestFamilyForbidden c) := by
  unfold sharedNearestFamilyForbidden
  rw [ofPred_exists]
  have h (i : I) : IsOpen {p : ℂ × ℂ | dist p.2 (c i) < dist p.1 (c i)} :=
    isOpen_lt (continuous_snd.dist continuous_const) (continuous_fst.dist continuous_const)
  exact (isOpen_iUnion h).measurableSet

theorem sharedNearestFamilyForbidden_section {I : Type*} (c : I → ℂ) (z : ℂ) :
    Prod.mk z ⁻¹' sharedNearestFamilyForbidden c = ⋃ i, ball (c i) (dist z (c i)) := by
  ext w
  simp only [sharedNearestFamilyForbidden, mem_preimage, mem_ofPred_eq, mem_iUnion, mem_ball]

def sharedNearestFamilyEvent {I : Type*} (c : I → ℂ) (i₀ : I) : Set State :=
  {p | ∀ i, nearestAtomAt (c i) p = nearestAtomAt (c i₀) p}

theorem measurableSet_sharedNearestFamilyEvent {I : Type*} [Countable I] (c : I → ℂ) (i₀ : I) :
    MeasurableSet (sharedNearestFamilyEvent c i₀) := by
  change MeasurableSet {p | ∀ i, nearestAtomAt (c i) p = nearestAtomAt (c i₀) p}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (measurable_nearestAtomAt (c i))
    (measurable_nearestAtomAt (c i₀))

set_option maxHeartbeats 9500000 in
theorem competitorFreeCandidateCount_eq_indicator_sharedNearestFamily
    {I : Type*} (c : I → ℂ) (i₀ : I) (p : State) (x : FinitePlanarPoisson.State)
    (B D : Set ℂ) (hBD : B ⊆ D)
    (hGuard : ∀ z ∈ B, Prod.mk z ⁻¹' sharedNearestFamilyForbidden c ⊆ D)
    (hI : Injective (radialSpectralPoint p))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hR : (FinitePlanarPoisson.configuration x).measure = (atoms p).restrict D)
    (hId : ∀ i, Injective (fun j ↦ dist (radialSpectralPoint p j) (c i)))
    (hTd : ∀ i, Tendsto (fun j ↦ dist (radialSpectralPoint p j) (c i)) atTop atTop) :
    FinitePlanarPoisson.competitorFreeCandidateCount B (sharedNearestFamilyForbidden c) x =
      (sharedNearestFamilyEvent c i₀ ∩ (nearestAtomAt (c i₀)) ⁻¹' B).indicator (1 : State → ℝ) p := by
  let v (i : Fin x.1) := x.2 i.val
  let z := nearestAtomAt (c i₀) p
  let E : Prop := p ∈ sharedNearestFamilyEvent c i₀ ∩ (nearestAtomAt (c i₀)) ⁻¹' B
  have hSimple := finiteActiveLabels_of_restrictedConfiguration p x D hI hA hR
  have hV (j : Fin x.1) : v j ∈ range (radialSpectralPoint p) ∩ D := by
    rw [← hSimple.2]
    exact mem_range_self j
  have hN (i : I) : nearestAtomAt (c i) p ∈ range (radialSpectralPoint p) := by
    rw [nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  have hMin (i : I) (w : ℂ) (hw : w ∈ range (radialSpectralPoint p)) (hne : nearestAtomAt (c i) p ≠ w) :
      dist (nearestAtomAt (c i) p) (c i) < dist w (c i) := by
    obtain ⟨k, rfl⟩ := hw
    exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (c i) p (hId i) (hTd i) k hne
  have hCandidate (j : Fin x.1) :
      (v j ∈ B ∧ ∀ k, (v j, v k) ∉ sharedNearestFamilyForbidden c) ↔ v j = z ∧ E := by
    constructor
    · intro h
      have hJ i : v j = nearestAtomAt (c i) p := by
        by_contra hn
        have hNear := hMin i (v j) (hV j).1 (Ne.symm hn)
        have hForb : (v j, nearestAtomAt (c i) p) ∈ sharedNearestFamilyForbidden c := ⟨i, hNear⟩
        have hD : nearestAtomAt (c i) p ∈ D := hGuard (v j) h.1 hForb
        have hRange : nearestAtomAt (c i) p ∈ range v := by
          rw [hSimple.2]
          exact ⟨hN i, hD⟩
        obtain ⟨k, hk⟩ := hRange
        exact h.2 k (hk.symm ▸ hForb)
      refine ⟨hJ i₀, fun i ↦ (hJ i).symm.trans (hJ i₀), ?_⟩
      change nearestAtomAt (c i₀) p ∈ B
      rw [← hJ i₀]
      exact h.1
    · rintro ⟨hj, hE⟩
      have hZ : z ∈ B := hE.2
      refine ⟨hj.symm ▸ hZ, fun k hk ↦ ?_⟩
      obtain ⟨i, hi⟩ := hk
      have hzi : nearestAtomAt (c i) p = z := hE.1 i
      rw [hj, ← hzi] at hi
      have hn : nearestAtomAt (c i) p ≠ v k := fun hh ↦ hi.ne (congrArg (fun w ↦ dist w (c i)) hh.symm)
      exact (hMin i (v k) (hV k).1 hn).not_gt hi
  have hExists (hE : E) : ∃ j, v j = z := by
    have hIn : z ∈ range v := by rw [hSimple.2]; exact ⟨hN i₀, hBD hE.2⟩
    exact hIn
  have hIndicator : (sharedNearestFamilyEvent c i₀ ∩ (nearestAtomAt (c i₀)) ⁻¹' B).indicator (1 : State → ℝ) p =
      if E then 1 else 0 := by
    by_cases h : E
    · rw [indicator_of_mem h, ite_eq_left h]
      rfl
    · rw [indicator_of_notMem h, ite_eq_right h]
  rw [hIndicator]
  rcases x with ⟨n, u⟩
  cases n with
  | zero =>
      have hNo : ¬ E := fun h ↦ (hExists h).elim (fun i _ ↦ Fin.elim0 i)
      change (0 : ℝ) = if E then 1 else 0
      rw [ite_eq_right hNo]
  | succ n =>
      change (∑ j : Fin (n + 1), iidExclusionTerm (B.indicator 1)
        ((sharedNearestFamilyForbidden c)ᶜ.indicator 1) j v) = if E then 1 else 0
      have hIrreflexive (w : ℂ) : (w, w) ∉ sharedNearestFamilyForbidden c := by simp [sharedNearestFamilyForbidden]
      simp_rw [iidExclusionTerm_indicator_noCompetitor_eq _ B _ hIrreflexive, hCandidate]
      by_cases hE : E
      · obtain ⟨j, hj⟩ := hExists hE
        have hEq (k : Fin (n + 1)) : v k = z ↔ k = j := by rw [← hj]; exact hSimple.1.eq_iff
        simp [hE, hEq]
      · simp [hE]

end NHBandPoisson.PlanarPoissonSample
