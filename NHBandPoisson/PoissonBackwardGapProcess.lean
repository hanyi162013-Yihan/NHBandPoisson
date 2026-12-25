module

public import NHBandPoisson.PoissonSwitchWaitingGeometry
public import NHBandPoisson.LocallyFiniteMeasureFiber

/-! Each switch is marked by the distance to its predecessor.
The marked counting measure is measurable and translation covariant. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

def backwardGapOfMeasure (M : LocallyFiniteBorelObservation ℝ) (t : ℝ) : ℝ≥0∞ :=
  positiveMeasureArrival (M.measure.map (fun y ↦ t-y))

theorem measurable_backwardGapOfMeasure :
    Measurable (uncurry backwardGapOfMeasure) := by
  let Ω := LocallyFiniteBorelObservation ℝ × ℝ
  let K (p : Ω) := p.1.measure
  have hK : Measurable K := LocallyFiniteBorelObservation.measurable_measure.comp measurable_fst
  have hFin (p : Ω) : IsLocallyFiniteMeasure (K p) := p.1.locallyFinite
  apply Measurable.iInf
  intro q
  let U : Set (Ω × ℝ) := {p | p.1.2-(q:ℝ) < p.2 ∧ p.2 < p.1.2}
  have hU : MeasurableSet U :=
    (measurableSet_lt ((measurable_snd.comp measurable_fst).sub_const (q:ℝ)) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  have hA (p : Ω) :
      (K p).map (fun y : ℝ ↦ p.2-y) (Ioo 0 (q:ℝ)) = K p (Prod.mk p ⁻¹' U) := by
    rw [Measure.map_apply (f := fun y : ℝ ↦ p.2-y) (measurable_const.sub measurable_id) measurableSet_Ioo]
    congr 1
    ext y
    change (0 < p.2-y ∧ p.2-y < (q:ℝ)) ↔ (p.2-(q:ℝ) < y ∧ y < p.2)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  change Measurable (fun p : Ω ↦ if (K p).map (fun y : ℝ ↦ p.2-y) (Ioo 0 (q:ℝ)) = 0
    then ⊤ else ENNReal.ofReal (q:ℝ))
  simp_rw [hA]
  exact Measurable.ite (measurableSet_eq_fun (measurable_measure_real_fiber_of_locallyFinite hK hFin hU)
    measurable_const) measurable_const measurable_const

theorem measurable_backwardGapOfMeasure_fixed (M : LocallyFiniteBorelObservation ℝ) :
    Measurable (backwardGapOfMeasure M) :=
  measurable_backwardGapOfMeasure.comp (measurable_const.prodMk measurable_id)

def lineBackwardGapMeasure (M : LocallyFiniteBorelObservation ℝ) : Measure (ℝ × ℝ≥0∞) :=
  M.measure.map (fun t ↦ (t,backwardGapOfMeasure M t))

theorem measurable_backwardGapPair (M : LocallyFiniteBorelObservation ℝ) :
    Measurable (fun t ↦ (t,backwardGapOfMeasure M t)) :=
  measurable_id.prodMk (measurable_backwardGapOfMeasure_fixed M)

theorem measurable_lineBackwardGapMeasure : Measurable lineBackwardGapMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let U := {p : LocallyFiniteBorelObservation ℝ × ℝ | (p.2,backwardGapOfMeasure p.1 p.2) ∈ B}
  have hU : MeasurableSet U :=
    (measurable_snd.prodMk measurable_backwardGapOfMeasure) hB
  have he (M : LocallyFiniteBorelObservation ℝ) : lineBackwardGapMeasure M B = M.measure (Prod.mk M ⁻¹' U) :=
    Measure.map_apply (measurable_backwardGapPair M) hB
  simp_rw [he]
  exact measurable_measure_real_fiber_of_locallyFinite LocallyFiniteBorelObservation.measurable_measure
    (fun M ↦ M.locallyFinite) hU

theorem backwardGapOfMeasure_translate (a t : ℝ) (M : LocallyFiniteBorelObservation ℝ) :
    backwardGapOfMeasure (translateLineSwitchObservation a M) (t-a) = backwardGapOfMeasure M t := by
  change positiveMeasureArrival ((M.measure.map (fun y : ℝ ↦ y-a)).map (fun y : ℝ ↦ t-a-y)) = _
  have hf : Measurable (fun y : ℝ ↦ y-a) := measurable_id.sub_const a
  have hg : Measurable (fun y : ℝ ↦ t-a-y) := measurable_const.sub measurable_id
  rw [Measure.map_map hg hf]
  unfold backwardGapOfMeasure
  congr 2
  funext y
  change t-a-(y-a) = _
  ring

def translateBackwardGapMark (a : ℝ) (p : ℝ × ℝ≥0∞) : ℝ × ℝ≥0∞ :=
  (p.1-a,p.2)

theorem measurable_translateBackwardGapMark (a : ℝ) : Measurable (translateBackwardGapMark a) :=
  (measurable_fst.sub_const a).prodMk measurable_snd

theorem lineBackwardGapMeasure_translate (a : ℝ) (M : LocallyFiniteBorelObservation ℝ) :
    lineBackwardGapMeasure (translateLineSwitchObservation a M) =
      (lineBackwardGapMeasure M).map (translateBackwardGapMark a) := by
  have hf : Measurable (fun y : ℝ ↦ y-a) := measurable_id.sub_const a
  change (M.measure.map (fun y : ℝ ↦ y-a)).map
      (fun t ↦ (t,backwardGapOfMeasure (translateLineSwitchObservation a M) t)) = _
  rw [Measure.map_map (measurable_backwardGapPair _) hf,lineBackwardGapMeasure,
    Measure.map_map (measurable_translateBackwardGapMark a)
      (measurable_backwardGapPair M)]
  congr 1
  funext t
  exact Prod.ext rfl (backwardGapOfMeasure_translate a t M)

theorem map_fst_lineBackwardGapMeasure (M : LocallyFiniteBorelObservation ℝ) :
    (lineBackwardGapMeasure M).map Prod.fst = M.measure := by
  rw [lineBackwardGapMeasure,Measure.map_map measurable_fst (measurable_backwardGapPair M)]
  exact Measure.map_id

namespace PlanarPoissonSample

def expectedPoissonLineBackwardGapMeasure : Measure (ℝ × ℝ≥0∞) :=
  law.bind (lineBackwardGapMeasure ∘ poissonLineSwitchObservation)

theorem map_expectedPoissonLineBackwardGapMeasure_translate (a : ℝ) :
    expectedPoissonLineBackwardGapMeasure.map (translateBackwardGapMark a) =
      expectedPoissonLineBackwardGapMeasure := by
  let μ := law.map poissonLineSwitchObservation
  have hMean : expectedPoissonLineBackwardGapMeasure = μ.bind lineBackwardGapMeasure :=
    (Measure.bind_map measurable_poissonLineSwitchObservation.aemeasurable
      measurable_lineBackwardGapMeasure.aemeasurable).symm
  rw [hMean,Measure.map_bind measurable_lineBackwardGapMeasure.aemeasurable
    (measurable_translateBackwardGapMark a).aemeasurable]
  have he : (fun M : LocallyFiniteBorelObservation ℝ ↦ (lineBackwardGapMeasure M).map (translateBackwardGapMark a)) =
      lineBackwardGapMeasure ∘ translateLineSwitchObservation a :=
    funext fun M ↦ (lineBackwardGapMeasure_translate a M).symm
  rw [he]
  change μ.bind (fun M ↦ lineBackwardGapMeasure (translateLineSwitchObservation a M)) = _
  rw [← Measure.bind_map (measurable_translateLineSwitchObservation a).aemeasurable
    measurable_lineBackwardGapMeasure.aemeasurable,show μ.map (translateLineSwitchObservation a) = μ from
    map_law_translateLineSwitchObservation a]

theorem map_fst_expectedPoissonLineBackwardGapMeasure :
    expectedPoissonLineBackwardGapMeasure.map Prod.fst = ENNReal.ofReal (4/Real.pi) • volume := by
  rw [← expectedPoissonLineSwitchMeasure_eq,expectedPoissonLineBackwardGapMeasure,
    Measure.map_bind (measurable_lineBackwardGapMeasure.comp measurable_poissonLineSwitchObservation).aemeasurable
      measurable_fst.aemeasurable]
  have h (p : State) : ((lineBackwardGapMeasure ∘ poissonLineSwitchObservation) p).map Prod.fst =
      (poissonLineSwitchObservation p).measure := map_fst_lineBackwardGapMeasure _
  simp_rw [h]
  rfl

end PlanarPoissonSample

end NHBandPoisson
