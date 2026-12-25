module

public import NHBandPoisson.PlanarPolarPairRadialGap
public import NHBandPoisson.NearestAtomDistanceLipschitz
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A fixed-domain integral for the disagreement probability divided
by separation, using positive polar radii and a scaled radial gap. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Classical

namespace NHBandPoisson.PlanarPoissonSample

def nearestPairPolarDensity (r : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  p.1.1 * p.2.1 * distinctNearestPairDensity 0 (r : ℂ)
    (Complex.polarCoord.symm p.1, Complex.polarCoord.symm p.2)

theorem measurable_nearestPairPolarDensity (r : ℝ) : Measurable (nearestPairPolarDensity r) := by
  exact ((measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd)).mul
    ((measurable_distinctNearestPairDensity 0 (r : ℂ)).comp
      ((measurable_complexPolarSymm.comp measurable_fst).prodMk (measurable_complexPolarSymm.comp measurable_snd)))

set_option maxHeartbeats 14500000 in
theorem nearestAtomDistanceDisagreement_eq_polarIntegral {r : ℝ} (hr : 0 ≤ r) :
    nearestAtomDistanceDisagreement r = ∫ p in polarPairIncreasingRadii, nearestPairPolarDensity r p := by
  let F := distinctNearestPairDensity 0 (r : ℂ)
  let P := polarRadiusMeasure.prod polarAngleMeasure
  let M := ((volume : Measure ℝ).restrict (Ioi 0)).prod polarAngleMeasure
  let D := polarPairPositiveRadii
  let A := {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.1}
  let G (p : (ℝ × ℝ) × (ℝ × ℝ)) := F (Complex.polarCoord.symm p.1, Complex.polarCoord.symm p.2)
  let W (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0 := p.1.1.toNNReal * p.2.1.toNNReal
  have hF : Measurable F := measurable_distinctNearestPairDensity _ _
  have hW : Measurable W := (measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst)).mul
    (measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd))
  have hD : MeasurableSet D := measurableSet_polarPairPositiveRadii
  have hA : MeasurableSet A := measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hDist : dist (0 : ℂ) (r : ℂ) = r := by
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr]
  have hPart : nearestAtomDistanceDisagreement r = ∫ p, F p := by
    have h := real_distinctNearestPair_mem_eq_integral_of_measurable 0 (r : ℂ) (B := univ) MeasurableSet.univ
    rw [preimage_univ, inter_univ, setIntegral_univ, real_distinctNearestPairEvent_eq, hDist] at h
    exact h
  have hPM : P = M.withDensity (fun p ↦ ENNReal.ofReal p.1) := prod_withDensity_left ENNReal.measurable_ofReal
  have hBase : M.prod M = (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict D :=
    restrict_volume_polarPairPositiveRadii.symm
  have hPW : P.prod P = ((volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict D).withDensity
      (fun p ↦ (W p : ℝ≥0∞)) := by
    have hMeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) := ENNReal.measurable_ofReal.comp measurable_fst
    rw [hPM, prod_withDensity hMeas hMeas, hBase]
    rfl
  have hMap := measurePreserving_complexPolarPairSymm
  rw [hPart, ← hMap.map_eq, integral_map hMap.aemeasurable hF.aestronglyMeasurable]
  change (∫ p, G p ∂P.prod P) = _
  rw [hPW, integral_withDensity_eq_integral_smul hW]
  calc
    _ = ∫ p in D, nearestPairPolarDensity r p := by
      apply setIntegral_congr_fun hD
      intro p hp
      have hp₀ : 0 < p.1.1 := hp.1.1
      have hp₁ : 0 < p.2.1 := hp.2.1
      simp only [nearestPairPolarDensity, W, NNReal.coe_mul, Real.coe_toNNReal _ hp₀.le, Real.coe_toNNReal _ hp₁.le,
        NNReal.smul_def, smul_eq_mul, G, F]
    _ = _ := by
      change (∫ p in D, nearestPairPolarDensity r p) = ∫ p in D ∩ A, nearestPairPolarDensity r p
      rw [← setIntegral_indicator hA]
      apply setIntegral_congr_fun hD
      intro p hp
      by_cases h : p ∈ A
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, nearestPairPolarDensity]
        have hNorm₀ : ‖Complex.polarCoord.symm p.1‖ = p.1.1 :=
          (Complex.norm_polarCoord_symm p.1).trans (abs_of_pos hp.1.1)
        have hNorm₁ : ‖Complex.polarCoord.symm p.2‖ = p.2.1 :=
          (Complex.norm_polarCoord_symm p.2).trans (abs_of_pos hp.2.1)
        have hNo : (Complex.polarCoord.symm p.1, Complex.polarCoord.symm p.2) ∉ distinctNearestPairEligible 0 (r : ℂ) := by
          intro he
          have hLt : dist (Complex.polarCoord.symm p.1) 0 < dist (Complex.polarCoord.symm p.2) 0 := he.1
          rw [dist_zero_right, dist_zero_right, hNorm₀, hNorm₁] at hLt
          exact h hLt
        rw [distinctNearestPairDensity, indicator_of_notMem hNo, mul_zero]

theorem nearestAtomDistanceDisagreement_div_eq_gapIntegral {r : ℝ} (hr : 0 < r) :
    nearestAtomDistanceDisagreement r / r =
      ∫ p in polarPairPositiveRadii, nearestPairPolarDensity r (polarPairGapRescale r p) := by
  rw [← integral_map (measurable_polarPairGapRescale r).aemeasurable
    (measurable_nearestPairPolarDensity r).aestronglyMeasurable, map_restrict_volume_polarPairGapRescale hr,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le), smul_eq_mul,
    ← nearestAtomDistanceDisagreement_eq_polarIntegral hr.le, div_eq_inv_mul]

end NHBandPoisson.PlanarPoissonSample
