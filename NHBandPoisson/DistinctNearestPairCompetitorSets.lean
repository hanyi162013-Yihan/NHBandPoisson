module

public import NHBandPoisson.FinitePoissonPairExclusionFormula
public import NHBandPoisson.PoissonSharedNearestFamilyPositionLaw

/-! Two different nearest atoms are an eligible ordered pair when
each beats the other at its own center and no competitor beats either. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Classical

namespace NHBandPoisson.PlanarPoissonSample

def distinctNearestPairEligible (a b : ℂ) : Set (ℂ × ℂ) :=
  {p | dist p.1 a < dist p.2 a ∧ dist p.2 b < dist p.1 b}

def distinctNearestPairForbidden (a b : ℂ) : Set ((ℂ × ℂ) × ℂ) :=
  {p | dist p.2 a < dist p.1.1 a ∨ dist p.2 b < dist p.1.2 b}

theorem measurableSet_distinctNearestPairEligible (a b : ℂ) : MeasurableSet (distinctNearestPairEligible a b) :=
  ((isOpen_lt (continuous_fst.dist continuous_const) (continuous_snd.dist continuous_const)).inter
    (isOpen_lt (continuous_snd.dist continuous_const) (continuous_fst.dist continuous_const))).measurableSet

theorem measurableSet_distinctNearestPairForbidden (a b : ℂ) : MeasurableSet (distinctNearestPairForbidden a b) :=
  ((isOpen_lt (continuous_snd.dist continuous_const) ((continuous_fst.comp continuous_fst).dist continuous_const)).union
    (isOpen_lt (continuous_snd.dist continuous_const) ((continuous_snd.comp continuous_fst).dist continuous_const))).measurableSet

theorem distinctNearestPairForbidden_section (a b : ℂ) (p : ℂ × ℂ) :
    Prod.mk p ⁻¹' distinctNearestPairForbidden a b = ball a (dist p.1 a) ∪ ball b (dist p.2 b) := by
  ext w
  rfl

def nearestPairAt (a b : ℂ) (p : State) : ℂ × ℂ :=
  (nearestAtomAt a p, nearestAtomAt b p)

theorem measurable_nearestPairAt (a b : ℂ) : Measurable (nearestPairAt a b) :=
  (measurable_nearestAtomAt a).prodMk (measurable_nearestAtomAt b)

def distinctNearestPairEvent (a b : ℂ) : Set State :=
  {p | nearestAtomAt a p ≠ nearestAtomAt b p}

theorem measurableSet_distinctNearestPairEvent (a b : ℂ) : MeasurableSet (distinctNearestPairEvent a b) :=
  (measurableSet_eq_fun (measurable_nearestAtomAt a) (measurable_nearestAtomAt b)).compl

theorem iidPairExclusionTerm_distinctNearestPairForbidden_eq {n : ℕ} (x : Fin (n + 2) → ℂ)
    (a b : ℂ) (B : Set (ℂ × ℂ)) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    let p := (x i, x (i.succAbove j))
    iidPairExclusionTerm ((B ∩ distinctNearestPairEligible a b).indicator 1)
      ((distinctNearestPairForbidden a b)ᶜ.indicator 1) i j x =
      if p ∈ B ∩ distinctNearestPairEligible a b ∧ ∀ k, (p, x k) ∉ distinctNearestPairForbidden a b
      then (1 : ℝ) else 0 := by
  intro p
  let G := distinctNearestPairForbidden a b
  let D := B ∩ distinctNearestPairEligible a b
  change D.indicator (1 : ℂ × ℂ → ℝ) p *
      (∏ k : Fin n, Gᶜ.indicator (1 : (ℂ × ℂ) × ℂ → ℝ) (p, x (i.succAbove (j.succAbove k)))) =
    if p ∈ D ∧ ∀ k, (p, x k) ∉ G then 1 else 0
  by_cases hD : p ∈ D
  · have h1 : (p, x i) ∉ G := by
      change ¬ (dist (x i) a < dist (x i) a ∨ dist (x i) b < dist (x (i.succAbove j)) b)
      exact not_or.mpr ⟨lt_irrefl _, (hD.2.2).not_gt⟩
    have h2 : (p, x (i.succAbove j)) ∉ G := by
      change ¬ (dist (x (i.succAbove j)) a < dist (x i) a ∨
        dist (x (i.succAbove j)) b < dist (x (i.succAbove j)) b)
      exact not_or.mpr ⟨(hD.2.1).not_gt, lt_irrefl _⟩
    have hAll : (∀ k : Fin n, (p, x (i.succAbove (j.succAbove k))) ∉ G) ↔ ∀ k, (p, x k) ∉ G := by
      rw [i.forall_iff_succAbove, j.forall_iff_succAbove]
      exact ⟨fun h ↦ ⟨h1, h2, h⟩, fun h ↦ h.2.2⟩
    rw [indicator_of_mem hD, Pi.one_apply, one_mul]
    by_cases h : ∀ k : Fin n, (p, x (i.succAbove (j.succAbove k))) ∉ G
    · rw [ite_eq_left ⟨hD, hAll.mp h⟩]
      exact Finset.prod_eq_one fun k _ ↦ indicator_of_mem (h k) _
    · rw [ite_eq_right (fun hp ↦ h (hAll.mpr hp.2))]
      push Not at h
      obtain ⟨k, hk⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem (not_not.mpr hk) _)
  · rw [indicator_of_notMem hD, zero_mul, ite_eq_right (fun hp ↦ hD hp.1)]

end NHBandPoisson.PlanarPoissonSample
