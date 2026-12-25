module

public import NHBandPoisson.PoissonSharedNearestWindowFormula
public import NHBandPoisson.PoissonPlaneRankDensity

/-! The full shared-nearest position measure has an integrable density.
Its total mass is the probability of sharing the nearest atom. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem integrable_exp_neg_radialArea_volume :
    Integrable (fun z : ℂ ↦ Real.exp (-radialArea z)) volume := by
  let f (z : ℂ) := Real.exp (-radialArea z)
  have hF : Measurable f := (Real.continuous_exp.comp continuous_radialArea.neg).measurable
  refine ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ Real.exp_nonneg _)).mpr ?_⟩
  have hMap : law.map (fun x ↦ radialSpectralPoint x 0) = volume.withDensity (fun z ↦ ENNReal.ofReal (f z)) := by
    simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using
      map_law_radialSpectralPoint_exp_density 0
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hMap,
    Measure.map_apply (measurable_radialSpectralPoint 0) MeasurableSet.univ, preimage_univ, measure_univ]
  exact ENNReal.one_lt_top

theorem integrable_sharedNearestDensity (a b : ℂ) :
    Integrable (sharedNearestDensity a b) volume := by
  let T (z : ℂ) := z - a
  have hT : MeasurePreserving T volume volume := by
    refine ⟨measurable_id.sub_const a, ?_⟩
    simpa only [T, sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℂ) (-a)
  have hD : Integrable (fun z : ℂ ↦ Real.exp (-radialArea (z - a))) volume :=
    hT.integrable_comp_of_integrable integrable_exp_neg_radialArea_volume
  apply hD.mono (measurable_sharedNearestDensity a b).aestronglyMeasurable
  filter_upwards with z
  unfold sharedNearestDensity
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  let U := ball a (dist z a) ∪ ball b (dist z b)
  have hB : Bornology.IsBounded U := isBounded_ball.union isBounded_ball
  have hArea : volume.real (ball a (dist z a)) = radialArea (z - a) := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal, NNReal.coe_real_pi, dist_eq_norm, radialArea, mul_comm]
  rw [← hArea]
  exact measureReal_mono subset_union_left (FinitePlanarPoisson.boundedWindow_volume_lt_top hB).ne

set_option maxHeartbeats 6500000 in
theorem real_sharedNearest_mem_eq_integral_of_measurable (a b : ℂ) {B : Set ℂ}
    (hB : MeasurableSet B) :
    law.real {p | nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B} =
      ∫ z in B, sharedNearestDensity a b z :=
  real_inter_preimage_eq_integral_of_boundedBorel law (nearestAtomAt a)
    {p | nearestAtomAt a p = nearestAtomAt b p} (integrable_sharedNearestDensity a b)
    (fun _ ↦ real_sharedNearest_mem_eq_integral a b) hB

theorem nearestAtomAt_eq_probability_eq_integral (a b : ℂ) :
    law.real {p | nearestAtomAt a p = nearestAtomAt b p} = ∫ z, sharedNearestDensity a b z := by
  simpa only [mem_univ, and_true, setIntegral_univ] using
    real_sharedNearest_mem_eq_integral_of_measurable a b (B := univ) MeasurableSet.univ

end NHBandPoisson.PlanarPoissonSample
