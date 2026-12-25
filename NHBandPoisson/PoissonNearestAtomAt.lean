module

public import NHBandPoisson.PoissonTranslatedRankMembership
public import NHBandPoisson.PoissonTwoDisjointCountLaw

/-! A positive count in a ball forces its center's nearest atom into
that ball. Each selected nearest atom has mass at least one. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def nearestAtomAt (a : ℂ) (p : State) : ℂ :=
  translatedRadialSpectralPoint a p 0 + a

theorem measurable_nearestAtomAt (a : ℂ) : Measurable (nearestAtomAt a) :=
  (measurable_translatedRadialSpectralPoint a 0).add_const a

theorem translatedWindow_ball_zero (a : ℂ) (r : ℝ) :
    translatedWindow a (ball 0 r) = ball a r := by
  ext w
  rw [translatedWindow_eq_preimage, mem_preimage, mem_ball_zero_iff, mem_ball, dist_eq_norm]

theorem nearestAtomAt_mem_ball_of_count_pos (a : ℂ) (p : State) {R : ℝ}
    (hOrder : StrictMono (fun q ↦ ‖translatedRadialSpectralPoint a p q‖))
    (hAtoms : (PlanarVagueMeasure.translate a (configuration p)).measure =
      Measure.sum (fun q ↦ Measure.dirac (translatedRadialSpectralPoint a p q)))
    (hC : 0 < borelWindowCount (ball a R) p) :
    nearestAtomAt a p ∈ ball a R := by
  let v := translatedRadialSpectralPoint a p
  have hMass : (PlanarVagueMeasure.translate a (configuration p)).measure (ball 0 R) ≠ 0 := by
    rw [measure_translate_configuration_apply a p measurableSet_ball, translatedWindow_ball_zero,
      atoms_apply_eq_borelWindowCount measurableSet_ball isBounded_ball]
    exact_mod_cast hC.ne'
  have hNear : ‖v 0‖ < R := by
    by_contra! h
    apply hMass
    rw [hAtoms, Measure.sum_apply _ measurableSet_ball]
    have hZero (j : ℕ) : Measure.dirac (v j) (ball 0 R) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_ball]
      exact indicator_of_notMem (fun hj ↦ ((h.trans (hOrder.monotone (Nat.zero_le j))).not_gt (mem_ball_zero_iff.mp hj))) _
    change (∑' j : ℕ, Measure.dirac (v j) (ball 0 R)) = 0
    simp_rw [hZero, tsum_zero]
  rw [mem_ball, dist_eq_norm, nearestAtomAt, add_sub_cancel_right]
  exact hNear

theorem one_le_atoms_singleton_nearestAtomAt (a : ℂ) (p : State)
    (hAtoms : atoms p = Measure.sum (fun q ↦ Measure.dirac (radialSpectralPoint p q))) :
    1 ≤ atoms p {nearestAtomAt a p} := by
  let q := escapingSequenceRankLabel (fun j ↦ dist (radialSpectralPoint p j) a) 0
  have he : nearestAtomAt a p = radialSpectralPoint p q := sub_add_cancel _ _
  rw [he, hAtoms, ← Measure.dirac_apply_of_mem (mem_singleton (radialSpectralPoint p q))]
  exact Measure.le_sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint p j)) q _

theorem nearestAtomAt_eq_of_shared_count_one {a b : ℂ} {p : State} {D : Set ℂ}
    (hAtoms : atoms p = Measure.sum (fun q ↦ Measure.dirac (radialSpectralPoint p q)))
    (hD : MeasurableSet D) (hDb : Bornology.IsBounded D) (hC : borelWindowCount D p = 1)
    (ha : nearestAtomAt a p ∈ D) (hb : nearestAtomAt b p ∈ D) :
    nearestAtomAt a p = nearestAtomAt b p := by
  by_contra hNe
  let U : Set ℂ := {nearestAtomAt a p} ∪ {nearestAtomAt b p}
  have hSub : U ⊆ D := union_subset (singleton_subset_iff.mpr ha) (singleton_subset_iff.mpr hb)
  have h := measure_mono (μ := atoms p) hSub
  have hDis : Disjoint ({nearestAtomAt a p} : Set ℂ) {nearestAtomAt b p} := disjoint_singleton.mpr hNe
  change atoms p (({nearestAtomAt a p} : Set ℂ) ∪ {nearestAtomAt b p}) ≤ atoms p D at h
  rw [measure_union hDis (measurableSet_singleton _),
    atoms_apply_eq_borelWindowCount hD hDb, hC, Nat.cast_one] at h
  have hTwo := add_le_add (one_le_atoms_singleton_nearestAtomAt a p hAtoms)
    (one_le_atoms_singleton_nearestAtomAt b p hAtoms)
  exact (by norm_num : ¬ (1 : ℝ≥0∞) + 1 ≤ 1) (hTwo.trans h)

end NHBandPoisson.PlanarPoissonSample
