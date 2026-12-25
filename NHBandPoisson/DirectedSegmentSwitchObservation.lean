module

public import NHBandPoisson.DirectedSegmentSwitchMarks
public import NHBandPoisson.CountableLabelImageMeasure
public import NHBandPoisson.SwitchMeasureFiniteEnumeration

/-! Counting the distinct marked ties gives a measurable finite
observation, with the finite witness enumeration as its atoms. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem measurableSet_mem_directedLineSwitchPairs {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (ij : I × I) :
    MeasurableSet {p | ij ∈ directedLineSwitchPairs (X p)} := by
  let f (p : Ω) := segmentPairTime (X p) ij
  have hf : Measurable f := measurable_segmentPairTime hX ij
  let d (i : I) (p : Ω) := dist (X p i) (f p : ℂ)
  have hd (i : I) : Measurable (d i) := (hX i).dist (Complex.continuous_ofReal.measurable.comp hf)
  have hMin : MeasurableSet {p | ∀ i : I, d ij.1 p ≤ d i p} := by
    have hEq : {p | ∀ i : I, d ij.1 p ≤ d i p} = ⋂ i : I, {p | d ij.1 p ≤ d i p} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hd ij.1) (hd i)
  exact (measurableSet_lt (Complex.continuous_re.measurable.comp (hX ij.1))
    (Complex.continuous_re.measurable.comp (hX ij.2))).inter hMin

theorem measurableSet_mem_directedSegmentSwitchPairs {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) (ij : I × I) :
    MeasurableSet {p | ij ∈ directedSegmentSwitchPairs (X p) r} := by
  have he : {p | ij ∈ directedSegmentSwitchPairs (X p) r} =
      {p | ij ∈ directedLineSwitchPairs (X p)} ∩ {p | segmentPairTime (X p) ij ∈ Ioo 0 r} := by
    ext p
    simp only [directedSegmentSwitchPairs,directedLineSwitchPairs,mem_ofPred_eq,mem_inter_iff]
    tauto
  rw [he]
  exact (measurableSet_mem_directedLineSwitchPairs hX ij).inter
    (measurable_segmentPairTime hX ij measurableSet_Ioo)

def directedSegmentSwitchObservation {I : Type*} (x y : I → ℂ) (r : ℝ) :
    FiniteBorelObservation SegmentSwitchMark :=
  ⟨finiteOrZeroMeasure (Measure.count.restrict (directedSegmentSwitchMarks x y r))⟩

theorem measurable_directedSegmentSwitchObservation {Ω I : Type*} [MeasurableSpace Ω] [Encodable I]
    {X Y : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i))
    (hY : ∀ i, Measurable (fun p ↦ Y p i)) (r : ℝ) :
    Measurable (fun p ↦ directedSegmentSwitchObservation (X p) (Y p) r) := by
  have hMark : ∀ ij : I × I, Measurable (fun p ↦ segmentPairMark (X p) (Y p) ij) :=
    fun ij ↦ (measurable_segmentPairTime hX ij).prodMk ((hY ij.1).prodMk (hY ij.2))
  have hM : Measurable (fun p ↦ Measure.count.restrict (directedSegmentSwitchMarks (X p) (Y p) r)) := by
    simp_rw [directedSegmentSwitchMarks_eq_image]
    exact measurable_count_restrict_labelImage (measurableSet_mem_directedSegmentSwitchPairs hX r) hMark
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  exact measurable_subtype_coe.comp (measurable_finiteOrZeroMeasure.comp hM)

theorem directedSegmentSwitchObservation_eq_ofAtoms {I E : Type*} [Fintype E]
    (x y : I → ℂ) (r : ℝ) {F : E → SegmentSwitchMark}
    (hInj : Injective F) (hRange : directedSegmentSwitchMarks x y r = range F) :
    directedSegmentSwitchObservation x y r = FiniteBorelObservation.ofAtoms Finset.univ F := by
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.injective
  apply FiniteMeasure.toMeasure_injective
  let M := Measure.count.restrict (directedSegmentSwitchMarks x y r)
  have h : M = ∑ e, Measure.dirac (F e) := by
    change Measure.count.restrict (directedSegmentSwitchMarks x y r) = _
    rw [hRange,count_restrict_range_eq_sum_dirac hInj]
  have : IsFiniteMeasure M := h.symm ▸ inferInstance
  change (finiteOrZeroMeasure M : Measure SegmentSwitchMark) = _
  rw [finiteOrZeroMeasure_coe,h]
  rfl

end NHBandPoisson
