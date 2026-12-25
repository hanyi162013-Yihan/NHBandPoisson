module

public import NHBandPoisson.SharedNearestConditionalMidpointLaw
public import NHBandPoisson.EntryDensity

/-! Conditioned on a shared nearest atom at large separation, its
position relative to the midpoint converges in total variation to a
circular Gaussian with real and imaginary variance one over four pi. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem circularGaussian_sharedNearestLimit_eq_withDensity :
    circularGaussian ((4 * Real.pi.toNNReal)⁻¹) =
      (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (2 * Real.exp (-(2 * radialArea z)))) := by
  let σ : ℝ≥0 := (4 * Real.pi.toNNReal)⁻¹
  have hσ : 0 < σ := by unfold σ; positivity
  change circularGaussian σ = _
  rw [circularGaussian_eq_withDensity hσ.ne']
  congr 1
  funext z
  have hReal : (σ : ℝ) = (4 * Real.pi)⁻¹ := by simp [σ, Real.toNNReal_of_nonneg Real.pi_pos.le]
  rw [circularGaussianDensity_eq_radial hσ, hReal]
  have hScale : 2 * Real.pi * (4 * Real.pi)⁻¹ = (2 : ℝ)⁻¹ := by field_simp [Real.pi_ne_zero]; ring
  have hVar : 2 * (4 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ := by field_simp [Real.pi_ne_zero]; ring
  rw [hScale, inv_inv, hVar, div_inv_eq_mul, radialArea]
  ring_nf

theorem real_circularGaussian_sharedNearestLimit_eq_setIntegral {B : Set ℂ} (hB : MeasurableSet B) :
    (circularGaussian ((4 * Real.pi.toNNReal)⁻¹)).real B = ∫ z in B, 2 * Real.exp (-(2 * radialArea z)) := by
  rw [circularGaussian_sharedNearestLimit_eq_withDensity, measureReal_def, withDensity_apply _ hB]
  have hI : Integrable (fun z : ℂ ↦ 2 * Real.exp (-(2 * radialArea z))) volume :=
    ((integral_exp_neg_smul_radialArea_volume (s := 2) (by norm_num)).1).const_mul _
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    hI.integrableOn.aestronglyMeasurable).symm

theorem tendstoUniformly_conditionalSharedNearestMidpointLaw :
    TendstoUniformly
      (fun R (B : {B : Set ℂ // MeasurableSet B}) ↦ (conditionalSharedNearestMidpointLaw R).real B.val)
      (fun B ↦ (circularGaussian ((4 * Real.pi.toNNReal)⁻¹)).real B.val) atTop := by
  let g (z : ℂ) := 2 * Real.exp (-(2 * radialArea z))
  have hI : Integrable g volume := ((integral_exp_neg_smul_radialArea_volume (s := 2) (by norm_num)).1).const_mul _
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [tendsto_integral_norm_normalizedSharedNearestDensity_sub.eventually (Iio_mem_nhds hε)] with R hR B
  have hIR := integrable_normalizedSharedNearestDensity R
  rw [Real.dist_eq, real_conditionalSharedNearestMidpointLaw_eq_setIntegral R B.property,
    real_circularGaussian_sharedNearestLimit_eq_setIntegral B.property, abs_sub_comm]
  change |(∫ z in B.val, normalizedSharedNearestDensity R z) - ∫ z in B.val, g z| < ε
  rw [← integral_sub hIR.integrableOn hI.integrableOn, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  exact (setIntegral_le_integral (hIR.sub hI).norm (ae_of_all _ fun _ ↦ norm_nonneg _)).trans_lt hR

end NHBandPoisson.PlanarPoissonSample
