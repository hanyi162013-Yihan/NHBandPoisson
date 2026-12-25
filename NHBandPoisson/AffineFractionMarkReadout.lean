module

public import NHBandPoisson.PoissonSeparatedShortMarkWindows

/-! Affine raw marks carry the original points and a local switch
time. Recentering and dividing time by the window length yields the
same fractional observation as a restriction of the centered process. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

open FiniteBorelObservation PlanarPoissonSample

set_option synthInstance.maxSize 1024

theorem map_finiteOrZeroMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Measure X) {f : X → Y} (hf : Measurable f) :
    (finiteOrZeroMeasure M).map f = finiteOrZeroMeasure (M.map f) := by
  have hI := Measure.isFiniteMeasure_map_iff (μ := M) hf.aemeasurable
  by_cases hM : IsFiniteMeasure M
  · have : IsFiniteMeasure (M.map f) := hI.mpr hM
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_map,finiteOrZeroMeasure_coe,finiteOrZeroMeasure_coe]
  · have hN : ¬ IsFiniteMeasure (M.map f) := fun h ↦ hM (hI.mp h)
    apply FiniteMeasure.toMeasure_injective
    simp [finiteOrZeroMeasure,hM,hN,FiniteMeasure.toMeasure_map]

def shiftAffineSwitchPoints (a : ℝ) (p : SegmentSwitchMark) : SegmentSwitchMark :=
  (p.1,p.2.1-(a:ℂ),p.2.2-(a:ℂ))

theorem continuous_shiftAffineSwitchPoints (a : ℝ) : Continuous (shiftAffineSwitchPoints a) := by
  unfold shiftAffineSwitchPoints
  fun_prop

theorem injective_shiftAffineSwitchPoints (a : ℝ) : Injective (shiftAffineSwitchPoints a) := by
  intro p q h
  have ht := congrArg (fun x : SegmentSwitchMark ↦ x.1) h
  change p.1 = q.1 at ht
  refine Prod.ext ht (Prod.ext ?_ ?_)
  · exact sub_left_inj.mp (congrArg (fun x : SegmentSwitchMark ↦ x.2.1) h)
  · exact sub_left_inj.mp (congrArg (fun x : SegmentSwitchMark ↦ x.2.2) h)

def normalizeAffineSwitchFractionMark (a r : ℝ) : SegmentSwitchMark → SegmentSwitchMark :=
  (unitTimeSwitchMark r ∘ centeredSegmentSwitchMark) ∘ shiftAffineSwitchPoints a

theorem continuous_normalizeAffineSwitchFractionMark (a r : ℝ) :
    Continuous (normalizeAffineSwitchFractionMark a r) :=
  ((continuous_unitTimeSwitchMark r).comp continuous_centeredSegmentSwitchMark).comp
    (continuous_shiftAffineSwitchPoints a)

theorem injective_unitTimeSwitchMark {r : ℝ} (hr : 0 < r) : Injective (unitTimeSwitchMark r) := by
  intro p q h
  have hT : p.1/r = q.1/r := congrArg Prod.fst h
  have he := congrArg (· * r) hT
  rw [div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne'] at he
  have hPair := congrArg (fun x : SegmentSwitchMark ↦ x.2) h
  change p.2 = q.2 at hPair
  exact Prod.ext he hPair

theorem normalizedAffineSwitchFractionMark_image {I : Type*} (x : I → ℂ) (a r : ℝ) :
    normalizeAffineSwitchFractionMark a r '' directedSegmentSwitchMarks (fun j ↦ x j-(a:ℂ)) x r =
      (unitTimeSwitchMark r ∘ translateCenteredSwitchMark a) ''
        (centeredLineSwitchMarks x ∩ Prod.fst ⁻¹' Ioo a (a+r)) := by
  let y (j : I) := x j-(a:ℂ)
  have he : shiftAffineSwitchPoints a '' directedSegmentSwitchMarks y x r =
      directedSegmentSwitchMarks y y r := by
    rw [directedSegmentSwitchMarks_eq_image,directedSegmentSwitchMarks_eq_image,image_image]
    rfl
  change ((unitTimeSwitchMark r ∘ centeredSegmentSwitchMark) ∘ shiftAffineSwitchPoints a) ''
    directedSegmentSwitchMarks y x r = _
  rw [image_comp (unitTimeSwitchMark r ∘ centeredSegmentSwitchMark) (shiftAffineSwitchPoints a),he,
    image_comp (unitTimeSwitchMark r) centeredSegmentSwitchMark,← centeredLineSwitchMarks_inter_time_Ioo,
    ← centeredLineSwitchMarks_inter_time_Ioo_translate x a r,← image_comp (unitTimeSwitchMark r)]

theorem normalizedAffinePoissonFractionMarkObservation_eq {a r : ℝ} (hr : 0 < r) (p : State) :
    pushforward (normalizeAffineSwitchFractionMark a r)
      (directedSegmentSwitchObservation (fun j ↦ radialSpectralPoint p j-(a:ℂ)) (radialSpectralPoint p) r) =
        poissonFractionMarkWindowAt a r p := by
  let x := radialSpectralPoint p
  let y (j : ℕ) := x j-(a:ℂ)
  let M := Measure.count.restrict (directedSegmentSwitchMarks y x r)
  let f := normalizeAffineSwitchFractionMark a r
  let g := unitTimeSwitchMark r ∘ translateCenteredSwitchMark a
  have hf : Measurable f := (continuous_normalizeAffineSwitchFractionMark a r).measurable
  have hg : Measurable g := ((continuous_unitTimeSwitchMark r).comp (continuous_translateCenteredSwitchMark a)).measurable
  have hU := injective_unitTimeSwitchMark hr
  have hfInj : Injective f := (hU.comp injective_centeredSegmentSwitchMark).comp
    (injective_shiftAffineSwitchPoints a)
  have hgInj : Injective g := hU.comp (injective_translateCenteredSwitchMark a)
  apply isEmbedding_finiteMeasure.injective
  change (finiteOrZeroMeasure M).map f =
    finiteOrZeroMeasure ((poissonLocalCenteredSwitchMeasure a r p).map g)
  rw [map_finiteOrZeroMeasure M hf]
  congr 1
  rw [poissonLocalCenteredSwitchMeasure,poissonCenteredLineSwitchMeasure,centeredLineSwitchCountingMeasure,
    Measure.restrict_restrict (measurable_fst measurableSet_Ioo),inter_comm,
    map_count_restrict_of_injective hg hgInj,
    show M = Measure.count.restrict (directedSegmentSwitchMarks y x r) from rfl,
    map_count_restrict_of_injective hf hfInj]
  exact congrArg Measure.count.restrict (normalizedAffineSwitchFractionMark_image x a r)

end NHBandPoisson
