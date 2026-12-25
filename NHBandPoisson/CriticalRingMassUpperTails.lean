module

public import NHBandPoisson.NormalizedExponentialMassBounds
public import NHBandPoisson.RingCenteredBridgeMaximumUpperTail
public import NHBandPoisson.CriticalRingMassPathLaw

/-! The centered bridge tail controls the normalized mass maximum,
relative participation, and entropy in critical profile limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem ae_unitIntervalMassStatistics_le_of_absolutelyContinuous_normalizedBridge
    (a : ℝ) {R : Measure C(unitInterval, ℝ)}
    (hR : R ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    ∀ᵐ f ∂R, 0 < ‖f‖ ∧ (unitIntervalMassStatistics f).1 ≤ ‖f‖ ∧
      (unitIntervalMassStatistics f).2 ≤ Real.log ‖f‖ := by
  let X := C(unitInterval, ℝ)
  have hS : MeasurableSet {f : X | 0 < ‖f‖ ∧ (unitIntervalMassStatistics f).1 ≤ ‖f‖ ∧
      (unitIntervalMassStatistics f).2 ≤ Real.log ‖f‖} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      ((measurableSet_le continuous_unitIntervalMassStatistics.fst.measurable continuous_norm.measurable).inter
        (measurableSet_le continuous_unitIntervalMassStatistics.snd.measurable
          (Real.measurable_log.comp continuous_norm.measurable)))
  apply hR.ae_le
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_unitIntervalNormalizedExponentialPath a).measurable.aemeasurable hS).mpr
  apply ae_of_all
  intro f
  let g := unitIntervalNormalizedExponentialPath a f
  have hPos (t : unitInterval) : 0 < g t := unitIntervalNormalizedExponentialPath_pos a f t
  have hNorm : 0 < ‖g‖ := hPos 0 |>.trans_le ((le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g 0))
  exact ⟨hNorm, unitIntervalMassStatistics_le_of_mean_one g hPos
    (unitIntervalPathMean_normalizedExponentialPath a f)⟩

theorem exists_eventually_massProfile_upperTails_of_normalizedBridge_comparison
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
      (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real U))
    {b : ℝ} (hb : 0 < b) (hb' : b < 4) :
    ∃ K > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      (R : Measure C(unitInterval, ℝ)).real {f | Real.exp x < ‖f‖} ≤ K * Real.exp (-(b / (2 * a ^ 2)) * x ^ 2) ∧
      (R : Measure C(unitInterval, ℝ)).real
        {f | Real.exp x < (unitIntervalMassStatistics f).1 ∨ x < (unitIntervalMassStatistics f).2} ≤
        K * Real.exp (-(b / (2 * a ^ 2)) * x ^ 2) := by
  let X := C(unitInterval, ℝ)
  let G := unitIntervalNormalizedExponentialPath a
  let P := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
  let Q := (P.map G : Measure X)
  let μ := (R : Measure X)
  let S := quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one
  have hG := (continuous_unitIntervalNormalizedExponentialPath a).measurable
  have hAC : μ ≪ Q := absolutelyContinuous_of_measureReal_le_sqrt (P := R) (Q := P.map G) hComp
  have hAE := ae_unitIntervalMassStatistics_le_of_absolutelyContinuous_normalizedBridge a hAC
  have hb0 : b < 4 * (1 - (0 : ℝ)) := by simpa only [sub_zero, mul_one] using hb'
  obtain ⟨L, hL, hTail⟩ := eventually_measureReal_centeredBridge_norm_gt_le_exp le_rfl zero_lt_one hb hb0
  have hScale : Tendsto (fun x : ℝ ↦ x / a) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (inv_pos.mpr ha) : Tendsto (fun x : ℝ ↦ a⁻¹ * x) atTop atTop)
  refine ⟨C * Real.sqrt L, mul_pos hC (Real.sqrt_pos.mpr hL), ?_⟩
  filter_upwards [hScale.eventually hTail] with x hx
  let U := {f : X | Real.exp x < ‖f‖}
  let V := {f : X | x / a < ‖f‖}
  have hU : MeasurableSet U := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hV : MeasurableSet V := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hSub : G ⁻¹' U ⊆ unitIntervalCenteredPath ⁻¹' V := by
    intro f hf
    have hBound := norm_unitIntervalNormalizedExponentialPath_le_exp_centered ha.le f
    have hExp : Real.exp x < Real.exp (a * ‖unitIntervalCenteredPath f‖) :=
      (show Real.exp x < ‖G f‖ from hf).trans_le hBound
    change x / a < ‖unitIntervalCenteredPath f‖
    exact (div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact Real.exp_lt_exp.mp hExp)
  have hQ : Q.real U ≤ (S : Measure X).real V := by
    change ((P : Measure X).map G).real U ≤ ((P : Measure X).map unitIntervalCenteredPath).real V
    rw [map_measureReal_apply hG hU, map_measureReal_apply unitIntervalCenteredPath.continuous.measurable hV]
    exact measureReal_mono hSub
  have hSquare : Real.sqrt (Real.exp (-b * (x / a) ^ 2)) =
      Real.exp (-(b / (2 * a ^ 2)) * x ^ 2) := by
    have he : Real.exp (-b * (x / a) ^ 2) =
        (Real.exp (-(b / (2 * a ^ 2)) * x ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp [ha.ne']
    rw [he, Real.sqrt_sq (Real.exp_nonneg _)]
  have hR : μ.real U ≤ C * Real.sqrt L * Real.exp (-(b / (2 * a ^ 2)) * x ^ 2) := by
    calc
      _ ≤ C * Real.sqrt (Q.real U) := hComp _ hU
      _ ≤ C * Real.sqrt (L * Real.exp (-b * (x / a) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQ.trans hx)) hC.le
      _ = _ := by rw [Real.sqrt_mul hL.le, hSquare, mul_assoc]
  refine ⟨hR, ?_⟩
  have hInc : {f : X | Real.exp x < (unitIntervalMassStatistics f).1 ∨
      x < (unitIntervalMassStatistics f).2} ≤ᵐ[μ] U := by
    filter_upwards [hAE] with f hf h
    change Real.exp x < ‖f‖
    rcases h with h | h
    · exact h.trans_le hf.2.1
    · have he := Real.exp_lt_exp.mpr (h.trans_le hf.2.2)
      rwa [Real.exp_log hf.1] at he
  exact (ENNReal.toReal_mono (measure_ne_top μ U) (measure_mono_ae hInc)).trans hR

end NHBandPoisson

