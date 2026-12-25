module

public import NHBandPoisson.PoissonSwitchGapDensity
public import NHBandPoisson.PoissonSwitchVoidDerivative
public import NHBandPoisson.PoissonObservationCellTail
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! The second derivative of the stationary switch void probability
agrees almost everywhere with the gap intensity density. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonBackwardGapRealIntensity_real_Ioi {s : ℝ} (hs : 0 ≤ s) :
    poissonBackwardGapRealIntensity.real (Ioi s) =
      poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s)) := by
  simp only [measureReal_def,poissonBackwardGapRealIntensity,
    Measure.map_apply ENNReal.measurable_toReal measurableSet_Ioi]
  congr 1
  apply measure_congr
  filter_upwards [ae_poissonBackwardGapIntensity_pos_lt_top] with g hg
  apply propext
  change s < g.toReal ↔ ENNReal.ofReal s < g
  have h := ENNReal.toReal_lt_toReal (a := ENNReal.ofReal s) ENNReal.ofReal_ne_top hg.2.ne
  simpa only [ENNReal.toReal_ofReal hs] using h

theorem integral_poissonBackwardGapIntensityDensity_Ioc_zero {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in Ioc 0 s, (poissonBackwardGapIntensityDensity x).toReal) =
      4/Real.pi - poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s)) := by
  change (∫ x in Ioc 0 s, (poissonBackwardGapRealIntensity.rnDeriv volume x).toReal) = _
  rw [Measure.setIntegral_toReal_rnDeriv poissonBackwardGapRealIntensity_absolutelyContinuous]
  have hAll : poissonBackwardGapRealIntensity.real (Ioi (0:ℝ)) = 4/Real.pi := by
    rw [poissonBackwardGapRealIntensity_real_Ioi le_rfl,ENNReal.ofReal_zero,
      show Ioi (0:ℝ≥0∞) = ({0} : Set ℝ≥0∞)ᶜ by
        ext g
        change (0:ℝ≥0∞) < g ↔ g ≠ 0
        exact pos_iff_ne_zero,
      measureReal_compl (measurableSet_singleton _),measureReal_def,measureReal_def,
      poissonBackwardGapIntensity_univ,poissonBackwardGapIntensity_zero_zero,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_zero,sub_zero]
  rw [← Ioc_union_Ioi_eq_Ioi hs,measureReal_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
    poissonBackwardGapRealIntensity_real_Ioi hs] at hAll
  linarith

theorem deriv_nearestAtomDistanceProbability_eq_integral_gapDensity {s : ℝ} (hs : 0 < s) :
    deriv nearestAtomDistanceProbability s =
      (∫ x in (0:ℝ)..s, (poissonBackwardGapIntensityDensity x).toReal)-4/Real.pi := by
  rw [(hasDerivAt_nearestAtomDistanceProbability hs).deriv,
    intervalIntegral.integral_of_le hs.le,integral_poissonBackwardGapIntensityDensity_Ioc_zero hs.le]
  ring

theorem ae_hasDerivAt_deriv_nearestAtomDistanceProbability :
    ∀ᵐ s ∂(volume : Measure ℝ), 0 < s →
      HasDerivAt (deriv nearestAtomDistanceProbability) (poissonBackwardGapIntensityDensity s).toReal s := by
  have hf : Integrable (fun s ↦ (poissonBackwardGapIntensityDensity s).toReal) volume :=
    Measure.integrable_toReal_rnDeriv
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable] with s h
  intro hs
  apply ((h 0).sub_const (4/Real.pi)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact deriv_nearestAtomDistanceProbability_eq_integral_gapDensity hx

theorem ae_hasDerivAt_poissonObservationCellLengthLaw_survival :
    ∀ᵐ s ∂(volume : Measure ℝ), 0 < s →
      HasDerivAt (fun x ↦ poissonObservationCellLengthLaw.real (Ioi (ENNReal.ofReal x)))
        (-s*(poissonBackwardGapIntensityDensity s).toReal) s := by
  filter_upwards [ae_hasDerivAt_deriv_nearestAtomDistanceProbability] with s hs
  intro hPos
  have hV := hasDerivAt_nearestAtomDistanceProbability hPos
  have h := hV.sub ((hasDerivAt_id s).mul (hs hPos))
  have he : -poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s)) -
      (1*deriv nearestAtomDistanceProbability s + s*(poissonBackwardGapIntensityDensity s).toReal) =
        -s*(poissonBackwardGapIntensityDensity s).toReal := by
    rw [hV.deriv]
    ring
  rw [show id s = s from rfl,he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hPos] with x hx
  change _ = nearestAtomDistanceProbability x - x*deriv nearestAtomDistanceProbability x
  rw [real_poissonObservationCellLengthLaw_Ioi hx.le,
    (hasDerivAt_nearestAtomDistanceProbability hx).deriv]
  ring

end NHBandPoisson.PlanarPoissonSample
