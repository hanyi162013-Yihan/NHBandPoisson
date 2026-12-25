module

public import NHBandPoisson.SharedNearestDiskArea
public import NHBandPoisson.PoissonSharedNearestPositionLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The shared-nearest distance profile admits Gaussian upper and lower
bounds with the same quadratic exponent at large separation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem integral_exp_neg_radialArea_volume :
    (∫ z : ℂ, Real.exp (-radialArea z)) = 1 := by
  have h := nearestAtomDistanceProbability_eq_integral 0
  rw [nearestAtomDistanceProbability_zero] at h
  have hEq (z : ℂ) : sharedNearestDensity 0 ((0 : ℝ) : ℂ) z = Real.exp (-radialArea z) := by
    rw [Complex.ofReal_zero, sharedNearestDensity, union_self, volumeReal_complex_ball 0 dist_nonneg,
      dist_zero_right, radialArea]
  simp_rw [hEq] at h
  exact h.symm

theorem integral_exp_neg_smul_radialArea_volume {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : ℂ ↦ Real.exp (-(s * radialArea z))) volume ∧
      (∫ z : ℂ, Real.exp (-(s * radialArea z))) = s⁻¹ := by
  let T (z : ℂ) := Real.sqrt s • z
  let f (z : ℂ) := Real.exp (-radialArea z)
  have hT : Measurable T := measurable_const_smul _
  have hF : Measurable f := (Real.continuous_exp.comp continuous_radialArea.neg).measurable
  have hMap : (volume : Measure ℂ).map T = ENNReal.ofReal s⁻¹ • volume := by
    rw [show T = (Real.sqrt s • ·) from rfl, Measure.map_addHaar_smul volume (Real.sqrt_pos_of_pos hs).ne',
      Complex.finrank_real_complex, Real.sq_sqrt hs.le, abs_of_nonneg (inv_nonneg.mpr hs.le)]
  have hEq (z : ℂ) : f (T z) = Real.exp (-(s * radialArea z)) := by
    change Real.exp (-(Real.pi * ‖Real.sqrt s • z‖^2)) = Real.exp (-(s * (Real.pi * ‖z‖^2)))
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hs.le]
    ring_nf
  have hComp : Integrable (f ∘ T) volume := by
    have h : Integrable f ((volume : Measure ℂ).map T) := by
      rw [hMap]
      exact integrable_exp_neg_radialArea_volume.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure h.aestronglyMeasurable hT.aemeasurable).mp h
  refine ⟨hComp.congr (ae_of_all _ hEq), ?_⟩
  simp_rw [← hEq]
  rw [← integral_map hT.aemeasurable hF.aestronglyMeasurable, hMap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), smul_eq_mul, integral_exp_neg_radialArea_volume, mul_one]

theorem nearestAtomDistanceProbability_gaussian_upper {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hs' : s ≤ 1) :
    nearestAtomDistanceProbability r ≤ s⁻¹ * Real.exp (-(1 - s) * (Real.pi * r^2 / 2)) := by
  rw [nearestAtomDistanceProbability_eq_integral]
  let S := Real.pi * r^2 / 2
  let c := Real.exp (-(1 - s) * S)
  let f (z : ℂ) := Real.exp (-(s * radialArea z))
  have hInt := integral_exp_neg_smul_radialArea_volume hs
  have hBound (z : ℂ) : sharedNearestDensity 0 (r : ℂ) z ≤ c * f z := by
    let A := volume.real (ball 0 (dist z (0 : ℂ)) ∪ ball (r : ℂ) (dist z (r : ℂ)))
    have hS : S ≤ A := by
      have hD : dist (0 : ℂ) (r : ℂ) = r := by rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr]
      have h := real_pi_mul_dist_sq_div_two_le_sharedNearestDiskArea 0 (r : ℂ) z
      rw [hD] at h
      exact h
    have hR : radialArea z ≤ A := by
      have hArea : volume.real (ball (0 : ℂ) (dist z (0 : ℂ))) = radialArea z := by
        rw [volumeReal_complex_ball 0 dist_nonneg, dist_zero_right, radialArea]
      rw [← hArea]
      exact measureReal_mono subset_union_left
        (FinitePlanarPoisson.boundedWindow_volume_lt_top (isBounded_ball.union isBounded_ball)).ne
    change Real.exp (-A) ≤ Real.exp (-(1 - s) * S) * Real.exp (-(s * radialArea z))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := add_le_add (mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hs'))
      (mul_le_mul_of_nonneg_left hR hs.le)
    linarith only [h, show (1 - s) * A + s * A = A by ring]
  have h := integral_mono (integrable_sharedNearestDensity 0 (r : ℂ)) (hInt.1.const_mul c) hBound
  change (∫ z, sharedNearestDensity 0 (r : ℂ) z) ≤ ∫ z, c * f z at h
  rw [integral_const_mul, show (∫ z, f z) = s⁻¹ from hInt.2, mul_comm] at h
  exact h

theorem nearestAtomDistanceProbability_gaussian_lower {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) :
    Real.pi * η^2 * Real.exp (-(2 * Real.pi * (r / 2 + η)^2)) ≤ nearestAtomDistanceProbability r := by
  rw [nearestAtomDistanceProbability_eq_integral]
  let A := ball ((r / 2 : ℝ) : ℂ) η
  let c := Real.exp (-(2 * Real.pi * (r / 2 + η)^2))
  have hA : MeasurableSet A := measurableSet_ball
  have hAb : Bornology.IsBounded A := isBounded_ball
  have hInt := integrable_sharedNearestDensity 0 (r : ℂ)
  have hBound : (∫ _z in A, c) ≤ ∫ z in A, sharedNearestDensity 0 (r : ℂ) z := by
    apply setIntegral_mono_on
      (integrableOn_const (FinitePlanarPoisson.boundedWindow_volume_lt_top hAb).ne) hInt.integrableOn hA
    intro z hz
    exact Real.exp_le_exp.mpr (neg_le_neg (sharedNearestDiskArea_le_around_real_midpoint hr hz))
  rw [setIntegral_const, smul_eq_mul, volumeReal_complex_ball _ hη.le] at hBound
  exact hBound.trans (setIntegral_le_integral hInt (ae_of_all _ fun _ ↦ Real.exp_nonneg _))

end NHBandPoisson.PlanarPoissonSample
