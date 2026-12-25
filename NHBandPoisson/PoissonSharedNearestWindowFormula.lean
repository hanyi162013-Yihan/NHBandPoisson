module

public import NHBandPoisson.PoissonSharedNearestExclusionReadout

/-! The location of a shared nearest atom has an exact density on every
bounded Borel window. The integrand is a Poisson void probability. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Classical

namespace NHBandPoisson.PlanarPoissonSample

def sharedNearestDensity (a b z : ℂ) : ℝ :=
  Real.exp (-volume.real (ball a (dist z a) ∪ ball b (dist z b)))

theorem measurable_sharedNearestDensity (a b : ℂ) : Measurable (sharedNearestDensity a b) := by
  let V := sharedNearestForbidden a b
  let U (z : ℂ) := volume (Prod.mk z ⁻¹' V)
  have hU : Measurable U := measurable_measure_prodMk_left (measurableSet_sharedNearestForbidden a b)
  have hEq : sharedNearestDensity a b = fun z ↦ Real.exp (-(U z).toReal) := by
    funext z
    simp only [sharedNearestDensity, measureReal_def, U, V, sharedNearestForbidden_section]
  rw [hEq]
  exact Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hU).neg)

theorem sharedNearestForbidden_subset_ball {a b z : ℂ} {r : ℝ} (hz : z ∈ ball 0 r) :
    Prod.mk z ⁻¹' sharedNearestForbidden a b ⊆ ball 0 (r + 2 * max ‖a‖ ‖b‖ + 1) := by
  have hz' := mem_ball_zero_iff.mp hz
  rw [sharedNearestForbidden_section]
  intro w hw
  have hBound (c : ℂ) (hc : ‖c‖ ≤ max ‖a‖ ‖b‖) (h : w ∈ ball c (dist z c)) :
      w ∈ ball 0 (r + 2 * max ‖a‖ ‖b‖ + 1) := by
    have h1 := dist_triangle w c (0 : ℂ)
    have h2 := dist_triangle z (0 : ℂ) c
    rw [dist_zero_right, dist_zero_right] at h1
    rw [dist_zero_right, dist_zero_left] at h2
    apply mem_ball_zero_iff.mpr
    linarith only [h1, h2, hz', hc, mem_ball.mp h]
  exact hw.elim (hBound a (le_max_left _ _)) (hBound b (le_max_right _ _))

set_option maxHeartbeats 12000000 in
theorem real_sharedNearest_mem_eq_integral (a b : ℂ) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    law.real {p | nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B} =
      ∫ z in B, sharedNearestDensity a b z := by
  obtain ⟨r, hr, hBR⟩ := hBb.subset_ball_lt 0 (0 : ℂ)
  let D := ball (0 : ℂ) (r + 2 * max ‖a‖ ‖b‖ + 1)
  have hDR : r ≤ r + 2 * max ‖a‖ ‖b‖ + 1 := by
    linarith only [le_max_left ‖a‖ ‖b‖, norm_nonneg a]
  have hBD : B ⊆ D := hBR.trans (ball_subset_ball hDR)
  have hGuard z (hz : z ∈ B) : Prod.mk z ⁻¹' sharedNearestForbidden a b ⊆ D :=
    sharedNearestForbidden_subset_ball (hBR hz)
  have hDPos : volume D ≠ 0 := (isOpen_ball.measure_pos volume ⟨0, mem_ball_self (hr.trans_le hDR)⟩).ne'
  let Q := {p : State | nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B}
  have hQ : MeasurableSet Q :=
    (measurableSet_eq_fun (measurable_nearestAtomAt a) (measurable_nearestAtomAt b)).inter
      ((measurable_nearestAtomAt a) hB)
  change law.real Q = _
  have hDensity : exclusionDensity (sharedNearestForbidden a b) = sharedNearestDensity a b := by
    funext z
    rw [exclusionDensity, sharedNearestForbidden_section, sharedNearestDensity]
  rw [← hDensity]
  apply real_exclusionReadout_eq_integral_of_ae_indicator hB measurableSet_ball isBounded_ball hDPos hBD
    (measurableSet_sharedNearestForbidden a b) hGuard hQ
  have hGood (c : ℂ) := (ae_distinct_radialSpectralPoint_distances c).and (ae_tendsto_radialSpectralPoint_dist_atTop c)
  filter_upwards [ae_atoms_eq_sum_radialSpectralPoint, hGood a, hGood b] with p hAtoms ha hb q hConf
  have hI : Injective (radialSpectralPoint p) := fun i j h ↦ ha.1 (congrArg (fun w : ℂ ↦ dist w a) h)
  rw [competitorFreeCandidateCount_eq_indicator_sharedNearest p q a b B D hBD hGuard hI hAtoms
    hConf ha.1 ha.2 hb.1 hb.2]
  by_cases hn : p ∈ Q
  · rw [indicator_of_mem hn, ite_eq_left (show nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B from hn)]
    rfl
  · rw [indicator_of_notMem hn, ite_eq_right (show ¬ (nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B) from hn)]

end NHBandPoisson.PlanarPoissonSample
