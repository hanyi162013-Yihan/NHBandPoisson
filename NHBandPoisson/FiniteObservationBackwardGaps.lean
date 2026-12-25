module

public import NHBandPoisson.PoissonBackwardGapLocalCount
public import NHBandPoisson.FiniteObservationPushforward
public import NHBandPoisson.SwitchMeasureFiniteEnumeration

/-! Internal predecessor gaps are a measurable readout of a finite
real point observation. The first point has no recorded gap. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem backwardGapOfMeasure_count_lt_top_iff (M : LocallyFiniteBorelObservation ℝ)
    {K : Set ℝ} (hM : M.measure = Measure.count.restrict K) (t : ℝ) :
    backwardGapOfMeasure M t < ∞ ↔ (Iio t ∩ K).Nonempty := by
  rw [backwardGapOfMeasure,positiveMeasureArrival_lt_top_iff,
    Measure.map_apply (f := fun y : ℝ ↦ t-y) (measurable_const.sub measurable_id) measurableSet_Ioi]
  have hPre : (fun y : ℝ ↦ t-y) ⁻¹' Ioi 0 = Iio t := by
    ext y
    exact sub_pos
  rw [hPre,hM,Measure.restrict_apply measurableSet_Iio,Measure.count_ne_zero_iff]

theorem backwardGapOfMeasure_count_eq_of_isGreatest (M : LocallyFiniteBorelObservation ℝ)
    {K : Set ℝ} (hM : M.measure = Measure.count.restrict K) {t u : ℝ}
    (hu : IsGreatest (Iio t ∩ K) u) :
    backwardGapOfMeasure M t = ENNReal.ofReal (t-u) := by
  let e := Homeomorph.subLeft t
  have he : (M.measure.map e) = Measure.count.restrict (e '' K) := by
    rw [hM,map_count_restrict_of_injective e.continuous.measurable e.injective]
  have hLeast : IsLeast (Ioi 0 ∩ e '' K) (t-u) := by
    refine ⟨⟨sub_pos.mpr hu.1.1,⟨u,hu.1.2,rfl⟩⟩,?_⟩
    rintro _ ⟨hv,⟨v,hvK,rfl⟩⟩
    have hvL : v < t := sub_pos.mp hv
    have h := hu.2 ⟨hvL,hvK⟩
    change t-u ≤ t-v
    linarith
  change positiveMeasureArrival (M.measure.map e) = _
  rw [he,positiveMeasureArrival_count_eq_of_isLeast hLeast]

def finiteObservationBackwardGap (M : FiniteBorelObservation ℝ) (t : ℝ) : ℝ≥0∞ :=
  backwardGapOfMeasure (locallyFiniteOrZeroRealMeasure M.finiteMeasure.toMeasure) t

def finiteObservationBackwardGapMarks (M : FiniteBorelObservation ℝ) : FiniteBorelObservation ℝ≥0∞ :=
  ⟨(finiteOrZeroMeasure
    ((lineBackwardGapMeasure (locallyFiniteOrZeroRealMeasure M.finiteMeasure.toMeasure)).restrict
      (Prod.snd ⁻¹' Iio ∞))).map Prod.snd⟩

theorem measurable_finiteObservationBackwardGapMarks : Measurable finiteObservationBackwardGapMarks := by
  let hM : Measurable (fun M : FiniteBorelObservation ℝ ↦ M.finiteMeasure.toMeasure) :=
    LocallyFiniteBorelObservation.measurable_measure.comp FiniteBorelObservation.continuous_finite.measurable
  let hR := measurable_restrict_measure (measurable_snd measurableSet_Iio :
      MeasurableSet (Prod.snd ⁻¹' Iio (∞:ℝ≥0∞) : Set (ℝ × ℝ≥0∞)))
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  simp only [finiteObservationBackwardGapMarks,FiniteMeasure.toMeasure_map]
  exact (Measure.measurable_map _ measurable_snd).comp
    (measurable_subtype_coe.comp (measurable_finiteOrZeroMeasure.comp
      (hR.comp (measurable_lineBackwardGapMeasure.comp (measurable_locallyFiniteOrZeroRealMeasure.comp hM)))))

theorem locallyFiniteOrZeroRealMeasure_of_finite (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (locallyFiniteOrZeroRealMeasure μ).measure = μ := by
  rw [locallyFiniteOrZeroRealMeasure,dite_eq_left (inferInstance : IsLocallyFiniteMeasure μ)]

theorem finiteObservationBackwardGapMarks_apply (M : FiniteBorelObservation ℝ)
    {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    (finiteObservationBackwardGapMarks M).finiteMeasure.toMeasure B =
      M.finiteMeasure.toMeasure {t | finiteObservationBackwardGap M t ∈ B ∧
        finiteObservationBackwardGap M t < ∞} := by
  let N := locallyFiniteOrZeroRealMeasure M.finiteMeasure.toMeasure
  let T : Set (ℝ × ℝ≥0∞) := Prod.snd ⁻¹' Iio ∞
  let Q := (lineBackwardGapMeasure N).restrict T
  have hN : N.measure = M.finiteMeasure.toMeasure := locallyFiniteOrZeroRealMeasure_of_finite _
  have : IsFiniteMeasure N.measure := hN ▸ inferInstance
  have : IsFiniteMeasure (lineBackwardGapMeasure N) :=
    Measure.isFiniteMeasure_map N.measure _
  have : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure ((lineBackwardGapMeasure N).restrict T))
  have hT : MeasurableSet T := measurable_snd measurableSet_Iio
  change ((finiteOrZeroMeasure Q).map Prod.snd : FiniteMeasure ℝ≥0∞).toMeasure B = _
  rw [FiniteMeasure.toMeasure_map,finiteOrZeroMeasure_coe,Measure.map_apply measurable_snd hB,
    show Q = (lineBackwardGapMeasure N).restrict T from rfl,Measure.restrict_apply (measurable_snd hB),
    lineBackwardGapMeasure,Measure.map_apply (measurable_backwardGapPair N) ((measurable_snd hB).inter hT),hN]
  rfl

theorem finiteObservationBackwardGapMarks_ofAtoms {I : Type*} (S : Finset I) (T : I → ℝ) :
    finiteObservationBackwardGapMarks (FiniteBorelObservation.ofAtoms S T) =
      FiniteBorelObservation.ofAtoms (S.filter (fun i ↦
        finiteObservationBackwardGap (FiniteBorelObservation.ofAtoms S T) (T i) < ∞))
        (fun i ↦ finiteObservationBackwardGap (FiniteBorelObservation.ofAtoms S T) (T i)) := by
  classical
  let M := FiniteBorelObservation.ofAtoms S T
  let G (i : I) := finiteObservationBackwardGap M (T i)
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.injective
  apply FiniteMeasure.toMeasure_injective
  ext B hB
  rw [finiteObservationBackwardGapMarks_apply M hB]
  have hm : Measurable (finiteObservationBackwardGap M) := measurable_backwardGapOfMeasure_fixed _
  have hA : MeasurableSet {t | finiteObservationBackwardGap M t ∈ B ∧ finiteObservationBackwardGap M t < ∞} :=
    (hm hB).inter (measurableSet_lt hm measurable_const)
  change (∑ i ∈ S, Measure.dirac (T i)) _ =
    (∑ i ∈ S.filter (fun i ↦ G i < ∞), Measure.dirac (G i)) B
  rw [Measure.finsetSum_apply,Measure.finsetSum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply' _ hA,Measure.dirac_apply' _ hB]
  change ({t | finiteObservationBackwardGap M t ∈ B ∧ finiteObservationBackwardGap M t < ∞}).indicator
    1 (T i) = if G i < ∞ then B.indicator 1 (G i) else 0
  have hI : T i ∈ {t | finiteObservationBackwardGap M t ∈ B ∧ finiteObservationBackwardGap M t < ∞} ↔
      G i ∈ B ∧ G i < ∞ := Iff.rfl
  by_cases hi : G i < ∞ <;> by_cases hbi : G i ∈ B <;>
    simp only [indicator_apply,hI,hi,hbi,and_false,and_true,ite_true,ite_false,Pi.one_apply]

end NHBandPoisson
