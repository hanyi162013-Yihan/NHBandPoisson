module

public import NHBandPoisson.PoissonSharedNearestFamilyReadout

/-! A shared nearest atom is a candidate with no competitor in either
of the two disks from the centers to the candidate. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Classical

namespace NHBandPoisson

def sharedNearestForbidden (a b : ℂ) : Set (ℂ × ℂ) :=
  {zw | dist zw.2 a < dist zw.1 a ∨ dist zw.2 b < dist zw.1 b}

theorem measurableSet_sharedNearestForbidden (a b : ℂ) : MeasurableSet (sharedNearestForbidden a b) :=
  ((isOpen_lt (continuous_snd.dist continuous_const) (continuous_fst.dist continuous_const)).union
    (isOpen_lt (continuous_snd.dist continuous_const) (continuous_fst.dist continuous_const))).measurableSet

theorem sharedNearestForbidden_section (a b z : ℂ) :
    Prod.mk z ⁻¹' sharedNearestForbidden a b = ball a (dist z a) ∪ ball b (dist z b) := by
  ext w
  rfl

theorem iidExclusionTerm_sharedNearestForbidden_eq {n : ℕ} (x : Fin (n + 1) → ℂ)
    (a b : ℂ) (B : Set ℂ) (j : Fin (n + 1)) :
    iidExclusionTerm (B.indicator 1) ((sharedNearestForbidden a b)ᶜ.indicator 1) j x =
      if x j ∈ B ∧ ∀ k, (x j, x k) ∉ sharedNearestForbidden a b then (1 : ℝ) else 0 :=
  iidExclusionTerm_indicator_noCompetitor_eq x B _ (fun z ↦ by simp [sharedNearestForbidden]) j

namespace PlanarPoissonSample

set_option maxHeartbeats 9000000 in
theorem competitorFreeCandidateCount_eq_indicator_sharedNearest
    (p : State) (x : FinitePlanarPoisson.State) (a b : ℂ) (B D : Set ℂ) (hBD : B ⊆ D)
    (hGuard : ∀ z ∈ B, Prod.mk z ⁻¹' sharedNearestForbidden a b ⊆ D)
    (hI : Injective (radialSpectralPoint p))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hR : (FinitePlanarPoisson.configuration x).measure = (atoms p).restrict D)
    (hIa : Injective (fun j ↦ dist (radialSpectralPoint p j) a))
    (hTa : Tendsto (fun j ↦ dist (radialSpectralPoint p j) a) atTop atTop)
    (hIb : Injective (fun j ↦ dist (radialSpectralPoint p j) b))
    (hTb : Tendsto (fun j ↦ dist (radialSpectralPoint p j) b) atTop atTop) :
    FinitePlanarPoisson.competitorFreeCandidateCount B (sharedNearestForbidden a b) x =
      if nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B then (1 : ℝ) else 0 := by
  let c : Bool → ℂ := fun i ↦ if i then b else a
  have hc : sharedNearestFamilyForbidden c = sharedNearestForbidden a b := by
    ext zw
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | false => exact Or.inl hi
      | true => exact Or.inr hi
    · rintro (h | h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
  have hS : sharedNearestFamilyEvent c false = {p | nearestAtomAt a p = nearestAtomAt b p} := by
    ext q
    constructor
    · intro h
      exact (show nearestAtomAt b q = nearestAtomAt a q from h true).symm
    · intro h i
      cases i with
      | false => rfl
      | true => exact h.symm
  have hId (i : Bool) : Injective (fun j ↦ dist (radialSpectralPoint p j) (c i)) := by
    cases i
    · exact hIa
    · exact hIb
  have hTd (i : Bool) : Tendsto (fun j ↦ dist (radialSpectralPoint p j) (c i)) atTop atTop := by
    cases i
    · exact hTa
    · exact hTb
  have h := competitorFreeCandidateCount_eq_indicator_sharedNearestFamily c false p x B D hBD
    (fun z hz ↦ by rw [hc]; exact hGuard z hz) hI hA hR hId hTd
  rw [hc, hS] at h
  rw [h]
  let Q := {q | nearestAtomAt a q = nearestAtomAt b q} ∩ nearestAtomAt a ⁻¹' B
  change Q.indicator (1 : State → ℝ) p = _
  by_cases hP : p ∈ Q
  · rw [indicator_of_mem hP, ite_eq_left (show nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B from hP)]
    rfl
  · rw [indicator_of_notMem hP, ite_eq_right (show ¬ (nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B) from hP)]

end PlanarPoissonSample

end NHBandPoisson
