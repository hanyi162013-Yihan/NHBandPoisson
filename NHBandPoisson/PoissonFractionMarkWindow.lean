module

public import NHBandPoisson.PoissonJointShortSwitchLaw
public import NHBandPoisson.OpenUnitUniformScaling

/-! The exact mean measure of the switch fractions and their displacement
marks on a segment of positive length. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def poissonFractionMarkWindow (r : ℝ) (p : State) : Measure SegmentSwitchMark :=
  (poissonLocalCenteredSwitchMeasure 0 r p).map (unitTimeSwitchMark r)

theorem measurable_poissonFractionMarkWindow (r : ℝ) :
    Measurable (poissonFractionMarkWindow r) :=
  (Measure.measurable_map _ (continuous_unitTimeSwitchMark r).measurable).comp
    (measurable_poissonLocalCenteredSwitchMeasure 0 r)

theorem law_bind_poissonLocalCenteredSwitchMeasure (r : ℝ) :
    law.bind (poissonLocalCenteredSwitchMeasure 0 r) =
      ((volume : Measure ℝ).restrict (Ioo 0 r)).prod poissonCenteredSwitchMarkIntensity := by
  rw [Measure.restrict_prod_eq_prod_univ,← expectedPoissonCenteredLineSwitchMeasure_prod,
    Set.prod_eq,preimage_univ,inter_univ]
  ext B hB
  rw [Measure.bind_apply hB (measurable_poissonLocalCenteredSwitchMeasure 0 r).aemeasurable,
    Measure.restrict_apply hB,
    expectedPoissonCenteredLineSwitchMeasure_apply (hB.inter (measurable_fst measurableSet_Ioo))]
  simp only [poissonLocalCenteredSwitchMeasure,zero_add,
    Measure.restrict_apply hB]

theorem law_bind_poissonFractionMarkWindow {r : ℝ} (hr : 0 < r) :
    law.bind (poissonFractionMarkWindow r) =
      ENNReal.ofReal (r*(4/Real.pi)) • (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark) := by
  have hF := (continuous_unitTimeSwitchMark r).measurable
  change law.bind (fun p ↦ (poissonLocalCenteredSwitchMeasure 0 r p).map (unitTimeSwitchMark r)) = _
  rw [← Measure.map_bind (measurable_poissonLocalCenteredSwitchMeasure 0 r).aemeasurable hF.aemeasurable,
    law_bind_poissonLocalCenteredSwitchMeasure,
    show unitTimeSwitchMark r = Prod.map (fun t : ℝ ↦ t/r) id from rfl,
    ← Measure.map_prod_map (f := fun t : ℝ ↦ t/r) _ _ (measurable_id.div_const r) measurable_id,
    Measure.map_id,map_volume_openInterval_div hr,Measure.prod_smul_left]
  have hI : poissonCenteredSwitchMarkIntensity =
      ENNReal.ofReal (4/Real.pi) • poissonCenteredSwitchMarkLaw := by
    rw [poissonCenteredSwitchMarkLaw,smul_smul,← ENNReal.ofReal_mul (by positivity),
      show (4/Real.pi)*(Real.pi/4) = 1 by field_simp [Real.pi_ne_zero],ENNReal.ofReal_one,one_smul]
  rw [hI,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul hr.le]
  rfl

def switchEndpointFractionMark (r : ℝ) (p : State) : SegmentSwitchMark :=
  (pairBisectorFraction r (nearestPairAt 0 (r:ℂ) p),switchEndpointDisplacements r p)

theorem measurable_switchEndpointFractionMark (r : ℝ) :
    Measurable (switchEndpointFractionMark r) := by
  have hB : Measurable (pairBisectorFraction r) := by unfold pairBisectorFraction; fun_prop
  exact (hB.comp (measurable_nearestPairAt _ _)).prodMk (measurable_switchEndpointDisplacements r)

theorem poissonFractionMarkWindow_eq_dirac_of_singleNearestSwitch
    {r : ℝ} (hr : 0 < r) {p : State} (hp : singleNearestSwitch r p) :
    poissonFractionMarkWindow r p = Measure.dirac (switchEndpointFractionMark r p) := by
  rw [poissonFractionMarkWindow,poissonLocalCenteredSwitchMeasure_eq_dirac_of_singleNearestSwitch hr hp,
    Measure.map_dirac' (continuous_unitTimeSwitchMark r).measurable]
  congr 1
  unfold unitTimeSwitchMark switchEndpointFractionMark
  rw [mul_div_cancel_left₀ _ hr.ne']

theorem conditionalSwitchFractionMarkProbability_toMeasure {r : ℝ} (hr : 0 < r) :
    (conditionalSwitchFractionMarkProbability r : Measure SegmentSwitchMark) =
      (cond law (distinctNearestPairEvent 0 (r:ℂ))).map (switchEndpointFractionMark r) := by
  change Measure.map (gapSwitchFractionMark r) (conditionalNearestPairGapProbability r : Measure _) = _
  rw [conditionalNearestPairGapProbability_toMeasure hr,conditionalNearestPairGapLaw,
    Measure.map_map (measurable_gapSwitchFractionMark r)
      ((measurable_nearestPairGapCoordinates r).comp (measurable_nearestPairAt _ _))]
  congr 1
  funext p
  let q := nearestPairAt 0 (r:ℂ) p
  exact Prod.ext (nearestPairGapBisectorFraction_coordinates hr q)
    (congrArg (clampedSwitchDisplacements r) (nearestPairGapPoint_coordinates hr q))

end NHBandPoisson.PlanarPoissonSample
