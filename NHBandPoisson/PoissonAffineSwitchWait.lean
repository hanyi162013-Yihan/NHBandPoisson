module

public import NHBandPoisson.PoissonObservationCellLaw
public import NHBandPoisson.PoissonAffineSwitchProcess
public import NHBandPoisson.CountingMeasureInjectiveMap

/-! The whole-line waits on an oriented affine line have the same
size-biased cell law. Their thresholds detect actual geometric ties. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem affineNearestTieTimes_neg_direction {I : Type*} (x : I → ℂ) (a u : ℂ) :
    affineNearestTieTimes x a (-u) = (fun t : ℝ ↦ -t) '' affineNearestTieTimes x a u := by
  ext t
  have h : t ∈ affineNearestTieTimes x a (-u) ↔ -t ∈ affineNearestTieTimes x a u := by
    simp only [affineNearestTieTimes,mem_ofPred_eq,Complex.ofReal_neg,neg_mul,mul_neg]
  rw [h]
  constructor
  · intro ht
    exact ⟨-t,ht,neg_neg t⟩
  · rintro ⟨v,hv,rfl⟩
    rwa [neg_neg]

namespace PlanarPoissonSample

def switchWaitPairOfObservation (M : LocallyFiniteBorelObservation ℝ) : ℝ≥0∞ × ℝ≥0∞ :=
  (positiveMeasureArrival (M.measure.map (fun t ↦ -t)),positiveMeasureArrival M.measure)

theorem measurable_switchWaitPairOfObservation : Measurable switchWaitPairOfObservation :=
  (measurable_positiveMeasureArrival.comp ((Measure.measurable_map _ measurable_neg).comp
    LocallyFiniteBorelObservation.measurable_measure)).prodMk
    (measurable_positiveMeasureArrival.comp LocallyFiniteBorelObservation.measurable_measure)

def affineSwitchWaitPair (a u : ℂ) (p : State) : ℝ≥0∞ × ℝ≥0∞ :=
  switchWaitPairOfObservation (affineSwitchObservation a u p)

theorem measurable_affineSwitchWaitPair (a u : ℂ) : Measurable (affineSwitchWaitPair a u) :=
  measurable_switchWaitPairOfObservation.comp (measurable_affineSwitchObservation a u)

theorem map_law_affineSwitchWaitPair (a u : ℂ) (hu : ‖u‖ = 1) :
    law.map (affineSwitchWaitPair a u) = splitPoissonObservationCellLaw := by
  change law.map (switchWaitPairOfObservation ∘ affineSwitchObservation a u) = _
  rw [← Measure.map_map measurable_switchWaitPairOfObservation (measurable_affineSwitchObservation a u),
    map_law_affineSwitchObservation a u hu,Measure.map_map measurable_switchWaitPairOfObservation
      measurable_poissonLineSwitchObservation,← poissonSwitchWaitLaw_eq_splitPoissonObservationCellLaw 0]
  congr 1
  funext p
  simp [switchWaitPairOfObservation,poissonSwitchWaitPair,backwardSwitchWait,forwardSwitchWait,Function.comp_def]

theorem ae_affineSwitchWaitPair_lt_ofReal_iff (a u : ℂ) (hu : ‖u‖ = 1) (r : ℝ) :
    ∀ᵐ p ∂law,
      ((affineSwitchWaitPair a u p).1 < ENNReal.ofReal r ↔
        (affineNearestTieTimes (radialSpectralPoint p) a (-u) ∩ Ioo 0 r).Nonempty) ∧
      ((affineSwitchWaitPair a u p).2 < ENNReal.ofReal r ↔
        (affineNearestTieTimes (radialSpectralPoint p) a u ∩ Ioo 0 r).Nonempty) := by
  filter_upwards [ae_affineSwitchObservation_measure_eq_count a u hu] with p hM
  have hNeg :
      ((affineSwitchObservation a u p).measure.map (fun t : ℝ ↦ -t)) =
        Measure.count.restrict (affineNearestTieTimes (radialSpectralPoint p) a (-u)) := by
    rw [hM,map_count_restrict_of_injective measurable_neg neg_injective,affineNearestTieTimes_neg_direction]
  constructor
  · change positiveMeasureArrival ((affineSwitchObservation a u p).measure.map (fun t : ℝ ↦ -t)) < _ ↔ _
    rw [hNeg,positiveMeasureArrival_lt_ofReal_iff,Measure.restrict_apply measurableSet_Ioo,
      Measure.count_ne_zero_iff,inter_comm]
  · change positiveMeasureArrival (affineSwitchObservation a u p).measure < _ ↔ _
    rw [hM,positiveMeasureArrival_lt_ofReal_iff,Measure.restrict_apply measurableSet_Ioo,
      Measure.count_ne_zero_iff,inter_comm]

theorem map_law_affineSwitchCellLengthFraction (a u : ℂ) (hu : ‖u‖ = 1) :
    law.map (observationCellLengthFraction ∘ affineSwitchWaitPair a u) =
      poissonObservationCellLengthLaw.prod openUnitUniform := by
  rw [← Measure.map_map measurable_observationCellLengthFraction (measurable_affineSwitchWaitPair a u),
    map_law_affineSwitchWaitPair a u hu,← poissonSwitchWaitLaw_eq_splitPoissonObservationCellLaw 0,
    map_poissonSwitchWaitLaw_observationCellLengthFraction]

theorem ae_affineSwitchWaitPair_mem_positiveFinite (a u : ℂ) (hu : ‖u‖ = 1) :
    ∀ᵐ p ∂law, affineSwitchWaitPair a u p ∈
      Ioo (0:ℝ≥0∞) ∞ ×ˢ Ioo (0:ℝ≥0∞) ∞ := by
  let K := Ioo (0:ℝ≥0∞) ∞ ×ˢ Ioo (0:ℝ≥0∞) ∞
  have hK : MeasurableSet K := measurableSet_Ioo.prod measurableSet_Ioo
  have h0 : ∀ᵐ p ∂law, poissonSwitchWaitPair 0 p ∈ K := by
    filter_upwards [ae_backwardSwitchWait_pos 0,ae_backwardSwitchWait_lt_top 0,
      ae_forwardSwitchWait_pos 0,ae_forwardSwitchWait_lt_top 0] with p hB hBT hF hFT
    exact ⟨⟨hB,hBT⟩,⟨hF,hFT⟩⟩
  have h := (ae_map_iff (measurable_poissonSwitchWaitPair 0).aemeasurable hK).mpr h0
  change ∀ᵐ p ∂poissonSwitchWaitLaw 0, p ∈ K at h
  rw [poissonSwitchWaitLaw_eq_splitPoissonObservationCellLaw,
    ← map_law_affineSwitchWaitPair a u hu] at h
  exact ae_of_ae_map (measurable_affineSwitchWaitPair a u).aemeasurable h

theorem continuousAt_observationCellLengthFraction {p : ℝ≥0∞ × ℝ≥0∞}
    (hp : p ∈ Ioo (0:ℝ≥0∞) ∞ ×ˢ Ioo (0:ℝ≥0∞) ∞) :
    ContinuousAt observationCellLengthFraction p := by
  have hP : 0 < p.1+p.2 := hp.1.1.trans_le le_self_add
  have hT : p.1+p.2 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hp.1.2.ne,hp.2.2.ne⟩
  have hD : (p.1+p.2).toReal ≠ 0 := (ENNReal.toReal_pos hP.ne' hT).ne'
  have hSum : ContinuousAt (fun q : ℝ≥0∞ × ℝ≥0∞ ↦ q.1+q.2) p :=
    (continuous_fst.add continuous_snd).continuousAt
  have h1 : ContinuousAt (fun q : ℝ≥0∞ × ℝ≥0∞ ↦ q.1.toReal) p :=
    (ENNReal.continuousAt_toReal hp.1.2.ne).comp continuous_fst.continuousAt
  have h2 : ContinuousAt (fun q : ℝ≥0∞ × ℝ≥0∞ ↦ (q.1+q.2).toReal) p := by
    have hToReal : ContinuousAt ENNReal.toReal (p.1+p.2) := ENNReal.continuousAt_toReal hT
    exact hToReal.comp (f := fun q : ℝ≥0∞ × ℝ≥0∞ ↦ q.1+q.2) hSum
  exact hSum.prodMk (h1.div h2 hD)

end PlanarPoissonSample

end NHBandPoisson
