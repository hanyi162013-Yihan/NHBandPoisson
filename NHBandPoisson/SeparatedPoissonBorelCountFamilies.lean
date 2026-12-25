module

public import NHBandPoisson.PoissonOrderedArrivalLaw
public import NHBandPoisson.TranslatedBorelWindowCountLimit
public import Mathlib.Probability.Independence.InfinitePi

/-! Windows may overlap at each center. Borel count vectors are independent
between separated centers and retain their full overlap law at each center. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson.PlanarPoissonSample

variable {C J : Type*} [Fintype C] [Fintype J]

theorem windowMembershipRegion_translatedWindow (B : J → Set ℂ)
    (a : ℂ) (K : Finset J) :
    windowMembershipRegion (fun j ↦ translatedWindow a (B j)) K =
      translatedWindow a (windowMembershipRegion B K) := by
  ext w
  simp only [translatedWindow_eq_preimage, windowMembershipRegion, mem_preimage, mem_ofPred_eq]

set_option maxHeartbeats 7000000 in
theorem map_law_separatedTranslatedBorelCountFamilies
    (B : C → J → Set ℂ) (a : C → ℂ)
    (hB : ∀ c j, MeasurableSet (B c j)) (hBb : ∀ c j, Bornology.IsBounded (B c j))
    (hSep : ∀ c c', c ≠ c' → ∀ j j',
      Disjoint (translatedWindow (a c) (B c j)) (translatedWindow (a c') (B c' j'))) :
    law.map (fun x c j ↦ borelWindowCount (translatedWindow (a c) (B c j)) x) =
      Measure.pi (fun c ↦ borelWindowCountVectorLaw (B c)) := by
  classical
  let P := WindowMembershipPatterns J
  let U c j := translatedWindow (a c) (B c j)
  let F (p : C × P) := windowMembershipRegion (B p.1) p.2.val
  let D (p : C × P) := windowMembershipRegion (U p.1) p.2.val
  have hU c j : MeasurableSet (U c j) := measurableSet_translatedWindow _ (hB _ _)
  have hUb c j : Bornology.IsBounded (U c j) := by
    obtain ⟨K, _, hSub⟩ := (hBb c j).subset_ball_lt 0 (0 : ℂ)
    exact isBounded_closedBall.subset (translatedWindow_subset_closedBall (hSub.trans ball_subset_closedBall) le_rfl)
  have hF (p : C × P) : MeasurableSet (F p) := measurableSet_windowMembershipRegion (hB p.1) _
  have hD (p : C × P) : MeasurableSet (D p) := measurableSet_windowMembershipRegion (hU p.1) _
  have hDb (p : C × P) : Bornology.IsBounded (D p) := isBounded_windowMembershipRegion (hUb p.1) p.2
  have hDDis (p q : C × P) (hpq : p ≠ q) : volume (D p ∩ D q) = 0 := by
    suffices Disjoint (D p) (D q) from by rw [this.inter_eq, measure_empty]
    rcases p with ⟨c, A⟩
    rcases q with ⟨c', A'⟩
    by_cases h : c = c'
    · subst c'
      exact pairwise_disjoint_windowMembershipRegion (U c) (fun hEq ↦ hpq (Prod.ext rfl hEq))
    · obtain ⟨j, hj⟩ := A.property
      obtain ⟨j', hj'⟩ := A'.property
      exact (hSep c c' h j j').mono (fun w hw ↦ (hw j).mpr hj) (fun w hw ↦ (hw j').mpr hj')
  let H (k : C × P → ℕ) (c : C) := windowCountsOfMembershipCounts (fun p ↦ k (c, p))
  let R (x : State) (p : C × P) := borelWindowCount (D p) x
  have hR : Measurable R := measurable_borelWindowCountVector hD
  have hH : Measurable H := Measurable.of_discrete
  have hRead (x : State) (c : C) (j : J) :
      H (R x) c j = borelWindowCount (U c j) x := by
    have h := windowCountsOfMembershipCounts_natCast_eq_measure (atoms x) (hU c)
      (fun p ↦ borelWindowCount (D (c,p)) x)
      (fun p ↦ atoms_apply_eq_borelWindowCount (hD (c,p)) (hDb (c,p)) x) j
    rw [atoms_apply_eq_borelWindowCount (hU c j) (hUb c j)] at h
    exact_mod_cast h
  have hM : law.map R = planarPoissonWindowCountVectorLaw D := borelWindowCountVectorLaw_eq_product hD hDb hDDis
  have hSame : planarPoissonWindowCountVectorLaw D = planarPoissonWindowCountVectorLaw F := by
    have hVol (p : C × P) : volume (D p) = volume (F p) := by
      change volume (windowMembershipRegion (fun j ↦ translatedWindow (a p.1) (B p.1 j)) p.2.val) = _
      rw [windowMembershipRegion_translatedWindow, volume_translatedWindow _ (hF p)]
    unfold planarPoissonWindowCountVectorLaw
    simp only [hVol]
  let e := MeasurableEquiv.curry C P ℕ
  let T (u : C → P → ℕ) (c : C) := windowCountsOfMembershipCounts (u c)
  have hT : Measurable T := Measurable.of_discrete
  let M c := planarPoissonWindowCountVectorLaw (fun p : P ↦ F (c,p))
  have hCurry : (planarPoissonWindowCountVectorLaw F).map e = Measure.pi M := by
    let m (c : C) (p : P) := poissonMeasure (volume (F (c,p))).toNNReal
    have h := Measure.infinitePi_map_curry (ι := C) (κ := P) (X := ℕ) (μ := m)
    simp_rw [Measure.infinitePi_eq_pi] at h
    exact h
  calc
    _ = (law.map R).map H := by
      rw [Measure.map_map hH hR]
      exact congrArg law.map (funext fun x ↦ funext fun c ↦ funext fun j ↦ (hRead x c j).symm)
    _ = ((planarPoissonWindowCountVectorLaw F).map e).map T := by
      rw [hM, hSame, Measure.map_map hT e.measurable]
      rfl
    _ = _ := by
      rw [hCurry, Measure.pi_map_pi (fun _ ↦ (Measurable.of_discrete : Measurable (windowCountsOfMembershipCounts (I := J))).aemeasurable)]
      exact congrArg Measure.pi (funext fun c ↦ (borelWindowCountVectorLaw_eq_membershipProduct (hB c) (hBb c)).symm)

end NHBandPoisson.PlanarPoissonSample
