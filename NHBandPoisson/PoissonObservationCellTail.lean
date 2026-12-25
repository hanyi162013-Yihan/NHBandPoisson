module

public import NHBandPoisson.PoissonObservationCellLaw
public import NHBandPoisson.PoissonBackwardGapTail

/-! The size-biased cell length has an exact survival identity
and a sharp Gaussian tail with a quadratic prefactor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonObservationCellLengthLaw_Ioi {s : ℝ} (hs : 0 ≤ s) :
    poissonObservationCellLengthLaw (Ioi (ENNReal.ofReal s)) =
      ENNReal.ofReal (nearestAtomDistanceProbability s) +
        ENNReal.ofReal s * poissonBackwardGapIntensity (Ioi (ENNReal.ofReal s)) := by
  let A := Ioi (ENNReal.ofReal s)
  let E (g : ℝ≥0∞) := ENNReal.ofReal (max (g.toReal-s) 0)
  have hE : Measurable E :=
    ((ENNReal.measurable_toReal.sub_const s).max measurable_const).ennreal_ofReal
  have hInd : A.indicator id =ᵐ[poissonBackwardGapIntensity]
      fun g ↦ E g + ENNReal.ofReal s * A.indicator 1 g := by
    filter_upwards [ae_poissonBackwardGapIntensity_pos_lt_top] with g hg
    by_cases hA : g ∈ A
    · have hLt : s < g.toReal := by
        have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hg.2.ne).mpr (show ENNReal.ofReal s < g from hA)
        rwa [ENNReal.toReal_ofReal hs] at h
      rw [indicator_of_mem hA,indicator_of_mem hA,Pi.one_apply,mul_one]
      change g = ENNReal.ofReal (max (g.toReal-s) 0) + ENNReal.ofReal s
      rw [max_eq_left (sub_nonneg.mpr hLt.le),← ENNReal.ofReal_add (sub_nonneg.mpr hLt.le) hs,
        sub_add_cancel,ENNReal.ofReal_toReal hg.2.ne]
    · have hLe : g.toReal ≤ s := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_not_gt hA)
        rwa [ENNReal.toReal_ofReal hs] at h
      rw [indicator_of_notMem hA,indicator_of_notMem hA,mul_zero,add_zero]
      change 0 = ENNReal.ofReal (max (g.toReal-s) 0)
      rw [max_eq_right (sub_nonpos.mpr hLe),ENNReal.ofReal_zero]
  change poissonObservationCellLengthLaw A = _
  rw [poissonObservationCellLengthLaw,withDensity_apply _ measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi,lintegral_congr_ae hInd,
    lintegral_add_left hE,lintegral_poissonBackwardGapIntensity_excess hs]
  have hA : MeasurableSet A := measurableSet_Ioi
  have hF : Measurable (A.indicator (1 : ℝ≥0∞ → ℝ≥0∞)) := measurable_const.indicator hA
  rw [lintegral_const_mul _ hF,lintegral_indicator_one hA]

theorem real_poissonObservationCellLengthLaw_Ioi {s : ℝ} (hs : 0 ≤ s) :
    poissonObservationCellLengthLaw.real (Ioi (ENNReal.ofReal s)) =
      nearestAtomDistanceProbability s +
        s * poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s)) := by
  rw [measureReal_def,poissonObservationCellLengthLaw_Ioi hs,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_ofReal (nearestAtomDistanceProbability_pos _).le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hs,← measureReal_def]

theorem tendsto_scaled_poissonObservationCellLengthLaw_survival :
    Tendsto (fun s : ℝ ↦ (Real.exp (Real.pi*s^2/2)/s^2)*
      poissonObservationCellLengthLaw.real (Ioi (ENNReal.ofReal s))) atTop (𝓝 (Real.pi/2)) := by
  have hInv : Tendsto (fun s : ℝ ↦ 1/s^2) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow,zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ ↦ s⁻¹) atTop (𝓝 0)).pow 2
  have h := (tendsto_exp_pi_mul_sq_half_mul_nearestAtomDistanceProbability.mul hInv).add
    tendsto_scaled_poissonBackwardGapIntensity_survival
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [real_poissonObservationCellLengthLaw_Ioi hs.le]
  field_simp

end NHBandPoisson.PlanarPoissonSample
