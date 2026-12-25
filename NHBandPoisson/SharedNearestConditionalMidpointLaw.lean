module

public import NHBandPoisson.NearestAtomDistanceSharpAsymptotic

/-! The conditional shared location, measured from the midpoint of
the centers, has the normalized scaled density. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def conditionalSharedNearestMidpointLaw (R : ℝ) : Measure ℂ :=
  (ProbabilityTheory.cond law {p | nearestAtomAt ((-R : ℝ) : ℂ) p = nearestAtomAt (R : ℂ) p}).map
    (nearestAtomAt ((-R : ℝ) : ℂ))

def normalizedSharedNearestDensity (R : ℝ) (z : ℂ) : ℝ :=
  (∫ w, scaledSharedNearestDensity R w)⁻¹ * scaledSharedNearestDensity R z

theorem integral_scaledSharedNearestDensity_pos (R : ℝ) :
    0 < ∫ z, scaledSharedNearestDensity R z := by
  unfold scaledSharedNearestDensity
  rw [integral_const_mul, ← nearestAtomAt_eq_probability_eq_integral, nearestAtomAt_eq_probability_eq_of_distance]
  exact mul_pos (Real.exp_pos _) (nearestAtomDistanceProbability_pos _)

theorem integrable_scaledSharedNearestDensity (R : ℝ) :
    Integrable (scaledSharedNearestDensity R) volume :=
  (integrable_sharedNearestDensity ((-R : ℝ) : ℂ) (R : ℂ)).const_mul _

theorem integrable_normalizedSharedNearestDensity (R : ℝ) :
    Integrable (normalizedSharedNearestDensity R) volume :=
  (integrable_scaledSharedNearestDensity R).const_mul _

theorem real_conditionalSharedNearestMidpointLaw_eq_setIntegral (R : ℝ) {B : Set ℂ} (hB : MeasurableSet B) :
    (conditionalSharedNearestMidpointLaw R).real B = ∫ z in B, normalizedSharedNearestDensity R z := by
  let a : ℂ := ((-R : ℝ) : ℂ)
  let b : ℂ := (R : ℂ)
  let S := {p | nearestAtomAt a p = nearestAtomAt b p}
  let c := Real.exp (2 * Real.pi * R^2)
  have hc : c ≠ 0 := Real.exp_ne_zero _
  have hp : 0 < law.real S := by
    change 0 < law.real {p | nearestAtomAt a p = nearestAtomAt b p}
    rw [nearestAtomAt_eq_probability_eq_of_distance]
    exact nearestAtomDistanceProbability_pos _
  have hReal : (∫ z, scaledSharedNearestDensity R z) = c * law.real S := by
    change (∫ z, c * sharedNearestDensity a b z) = _
    rw [integral_const_mul, ← nearestAtomAt_eq_probability_eq_integral]
  have hIB : (∫ z in B, sharedNearestDensity a b z) =
      (∫⁻ z in B, ENNReal.ofReal (sharedNearestDensity a b z)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      (measurable_sharedNearestDensity a b).aestronglyMeasurable
  change ((ProbabilityTheory.cond law S).map (nearestAtomAt a)).real B = _
  rw [map_cond_law_nearestAtomAt_eq_withDensity, measureReal_def, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, withDensity_apply _ hB, ← hIB]
  change (law.real S)⁻¹ * (∫ z in B, sharedNearestDensity a b z) = _
  unfold normalizedSharedNearestDensity
  rw [hReal, integral_const_mul]
  change (law.real S)⁻¹ * (∫ z in B, sharedNearestDensity a b z) =
    (c * law.real S)⁻¹ * (∫ z in B, c * sharedNearestDensity a b z)
  rw [integral_const_mul]
  field_simp [hc, hp.ne']

theorem tendsto_normalizedSharedNearestDensity (z : ℂ) :
    Tendsto (fun R ↦ normalizedSharedNearestDensity R z) atTop
      (𝓝 (2 * Real.exp (-(2 * radialArea z)))) := by
  have h := (tendsto_integral_scaledSharedNearestDensity.inv₀ (by norm_num)).mul (tendsto_scaledSharedNearestDensity z)
  simpa only [normalizedSharedNearestDensity, one_div, inv_inv] using h

theorem tendsto_integral_norm_normalizedSharedNearestDensity_sub :
    Tendsto (fun R ↦ ∫ z, ‖normalizedSharedNearestDensity R z - 2 * Real.exp (-(2 * radialArea z))‖)
      atTop (𝓝 0) := by
  let g (z : ℂ) := 2 * Real.exp (-(2 * radialArea z))
  have hG : Measurable g := measurable_const.mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_radialArea.measurable).neg)
  have hDominating : Integrable (fun z : ℂ ↦ 6 * Real.exp (-radialArea z)) volume :=
    integrable_exp_neg_radialArea_volume.const_mul _
  have h : Tendsto (fun R : ℝ ↦ ∫ z, ‖normalizedSharedNearestDensity R z - g z‖) atTop
      (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ 6 * Real.exp (-radialArea z)) ?_ ?_ hDominating ?_
    · exact Eventually.of_forall fun R ↦ (((measurable_const.mul (measurable_scaledSharedNearestDensity R)).sub hG).norm).aestronglyMeasurable
    · filter_upwards [tendsto_integral_scaledSharedNearestDensity.eventually (Ioi_mem_nhds (show (1/4 : ℝ) < 1/2 by norm_num))] with R hR
      exact ae_of_all _ fun z ↦ by
        have hm : (0 : ℝ) < ∫ w, scaledSharedNearestDensity R w :=
          (show (0 : ℝ) < 1 / 4 by norm_num).trans hR
        have hInv : (∫ w, scaledSharedNearestDensity R w)⁻¹ ≤ 4 := by
          have h' := one_div_le_one_div_of_le (show (0 : ℝ) < 1 / 4 by norm_num) hR.le
          simpa only [one_div, inv_div, div_one, inv_inv] using h'
        have hNonneg : 0 ≤ normalizedSharedNearestDensity R z :=
          mul_nonneg (inv_nonneg.mpr hm.le) (scaledSharedNearestDensity_nonneg R z)
        have hZ : normalizedSharedNearestDensity R z ≤ 4 * Real.exp (-radialArea z) :=
          mul_le_mul hInv (scaledSharedNearestDensity_le R z) (scaledSharedNearestDensity_nonneg R z) (by norm_num)
        have hg : g z ≤ 2 * Real.exp (-radialArea z) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.exp_le_exp.mpr (by linarith only [radialArea_nonneg z])
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        refine (norm_sub_le _ _).trans ?_
        rw [Real.norm_of_nonneg hNonneg, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))]
        linarith only [hZ, hg]
    · exact ae_of_all _ fun z ↦ by
        simpa only [g, sub_self, norm_zero] using ((tendsto_normalizedSharedNearestDensity z).sub_const (g z)).norm
  simpa only [integral_zero, g] using h

end NHBandPoisson.PlanarPoissonSample
