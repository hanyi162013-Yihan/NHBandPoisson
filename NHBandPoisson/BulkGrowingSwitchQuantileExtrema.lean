module

public import NHBandPoisson.BandSwitchEmpiricalCDF
public import NHBandPoisson.PoissonSwitchQuantileExtrema

/-! In both matrix views the signed quantile maxima are the swapped
signed empirical-CDF maxima, and have the same diagonal bridge limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointCountNormalizedSwitchQuantileExtremePair {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ × ℝ :=
  unitIntervalScaledDiscrepancyExtrema (Real.sqrt (bandSegmentSwitchCountAtNat s z r A v))
    (bandSwitchEmpiricalQuantile s z r A v)

theorem bandJointCountNormalizedSwitchQuantileExtremePair_eq_csSup {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool) :
    bandJointCountNormalizedSwitchQuantileExtremePair s z r A v =
      (sSup (range fun u : unitInterval ↦ bandCountNormalizedSwitchQuantileDiscrepancy s z r A v u),
        sSup (range fun u : unitInterval ↦ -bandCountNormalizedSwitchQuantileDiscrepancy s z r A v u)) :=
  rfl

theorem bandJointCountNormalizedSwitchQuantileExtremePair_eq_swap {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool) :
    bandJointCountNormalizedSwitchQuantileExtremePair s z r A v =
      (bandJointCountNormalizedRawSwitchBridgeExtremePair s z r A v).swap := by
  by_cases hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite
  · unfold bandJointCountNormalizedSwitchQuantileExtremePair bandSwitchEmpiricalQuantile
    rw [unitIntervalScaledDiscrepancyExtrema_generalizedInverse (monotone_bandSwitchEmpiricalCDF s z r A v)
      (Real.sqrt_nonneg _),bandJointCountNormalizedRawSwitchBridgeExtremePair_eq_csSup _ _ _ _ _ hFin]
    unfold unitIntervalScaledDiscrepancyExtrema
    simp only [bandSwitchEmpiricalCDF_discrepancy_eq]
  · have hInf : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Infinite :=
      hFin
    have hN : bandSegmentSwitchCountAtNat s z r A v = 0 := by
      unfold bandSegmentSwitchCountAtNat
      rw [Set.Infinite.ncard hInf,Nat.cast_zero]
    unfold bandJointCountNormalizedSwitchQuantileExtremePair bandJointCountNormalizedRawSwitchBridgeExtremePair
    rw [unitIntervalScaledDiscrepancyExtrema_eq_smul (Real.sqrt_nonneg _)]
    simp [bandSwitchCountRealRate,hN]

theorem measurable_bandJointCountNormalizedSwitchQuantileExtremePair {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointCountNormalizedSwitchQuantileExtremePair (W:=W) (L:=L) s z r) := by
  apply Measurable.of_eval
  intro v
  have he : (fun A : BandMatrix W L ↦ bandJointCountNormalizedSwitchQuantileExtremePair s z r A v) =
      Prod.swap ∘ (fun A ↦ bandJointCountNormalizedRawSwitchBridgeExtremePair s z r A v) :=
    funext fun A ↦ bandJointCountNormalizedSwitchQuantileExtremePair_eq_swap s z r A v
  rw [he]
  exact measurable_swap.comp
    ((measurable_pi_apply v).comp (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair s z r))

def bandJointCountNormalizedSwitchQuantileExtremePairLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ × ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCountNormalizedSwitchQuantileExtremePair s z r)

private theorem poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_map_swap :
    poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw.map
      (fun (g : Bool → ℝ × ℝ) v ↦ (g v).swap) = poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonCountNormalizedSwitchBridgeExtremePairLimitLaw : Measure (ℝ × ℝ))
  let d (p : ℝ × ℝ) (_ : Bool) := p
  let K (g : Bool → ℝ × ℝ) (v : Bool) := (g v).swap
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  have hK : Measurable K := measurable_pi_iff.mpr fun v ↦ measurable_swap.comp (measurable_pi_apply v)
  have hS : μ.map Prod.swap = μ :=
    congrArg ProbabilityMeasure.toMeasure poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_map_swap
  have he : K ∘ d = d ∘ Prod.swap := rfl
  change (μ.map d).map K = μ.map d
  rw [Measure.map_map hK hd,he,← Measure.map_map hd measurable_swap,hS]

theorem tendsto_bandJointCountNormalizedSwitchQuantileExtremePairLaw_of_cdf_extrema
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeExtremePairLaw
      (W:=W n) (L:=L n) (s n) (z n) (r n)) atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)) :
    Tendsto (fun n ↦ bandJointCountNormalizedSwitchQuantileExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw) := by
  let K (g : Bool → ℝ × ℝ) (v : Bool) := (g v).swap
  have hK : Continuous K := continuous_pi fun v ↦ continuous_swap.comp (continuous_apply v)
  have h := (ProbabilityMeasure.continuous_map hK).continuousAt.tendsto.comp hLaw
  rw [show poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw.map K = _ from
    poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_map_swap] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let μ := matrixLaw (W n) (L n)
  let R := bandJointCountNormalizedRawSwitchBridgeExtremePair (W:=W n) (L:=L n) (s n) (z n) (r n)
  change (μ.map R).map K = μ.map (bandJointCountNormalizedSwitchQuantileExtremePair (s n) (z n) (r n))
  rw [Measure.map_map hK.measurable (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair _ _ _)]
  congr 1
  funext A v
  exact (bandJointCountNormalizedSwitchQuantileExtremePair_eq_swap (s n) (z n) (r n) A v).symm

theorem tendsto_measureReal_bandCountNormalizedSwitchQuantileExtremePair_rectangle
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedSwitchQuantileExtremePairLaw
      (W:=W n) (L:=L n) (s n) (z n) (r n)) atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw))
    (b : Bool) (u v : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
      ((fun A ↦ bandJointCountNormalizedSwitchQuantileExtremePair (s n) (z n) (r n) A b) ⁻¹' (Iic u ×ˢ Iic v)))
      atTop (𝓝 (poissonCountNormalizedSwitchBridgeExtremePairCDF u v)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply b)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_eval] at h
  refine (tendsto_measureReal_countNormalizedBridgeExtremePair_rectangle_of_tendsto h u v).congr fun n ↦ ?_
  let R := bandJointCountNormalizedSwitchQuantileExtremePair (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  have hR : Measurable R := measurable_bandJointCountNormalizedSwitchQuantileExtremePair _ _ _
  change ((μ.map R).map (fun g : Bool → ℝ × ℝ ↦ g b)).real (Iic u ×ˢ Iic v) =
    μ.real ((fun A ↦ R A b) ⁻¹' (Iic u ×ˢ Iic v))
  rw [Measure.map_map (measurable_pi_apply b) hR]
  exact congrArg ENNReal.toReal
    (Measure.map_apply ((measurable_pi_apply b).comp hR) (measurableSet_Iic.prod measurableSet_Iic))

end NHBandPoisson
