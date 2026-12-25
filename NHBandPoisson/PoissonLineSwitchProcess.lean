module

public import NHBandPoisson.LineProperTieTimes
public import NHBandPoisson.PoissonRealSwitchTranslation
public import NHBandPoisson.LocallyFiniteVagueBorelMass
public import NHBandPoisson.CountingMeasureInjectiveMap

/-! The switch times of the planar Poisson nearest-atom map, restricted
to the real axis, form a stationary locally finite point process. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem measurableSet_isLocallyFiniteMeasure_real :
    MeasurableSet {M : Measure ℝ | IsLocallyFiniteMeasure M} := by
  have he : {M : Measure ℝ | IsLocallyFiniteMeasure M} =
      ⋂ n : ℕ, {M | M (Icc (-(n:ℝ)) n) < ∞} := by
    ext M
    simp only [mem_ofPred_eq,mem_iInter]
    exact isLocallyFiniteMeasure_iff_Icc_nat M
  rw [he]
  exact MeasurableSet.iInter fun n ↦ measurableSet_lt
    (Measure.measurable_coe measurableSet_Icc) measurable_const

def locallyFiniteOrZeroRealMeasure (M : Measure ℝ) : LocallyFiniteBorelObservation ℝ := by
  classical
  exact if h : IsLocallyFiniteMeasure M then ⟨M,h⟩ else ⟨0,inferInstance⟩

theorem measurable_locallyFiniteOrZeroRealMeasure : Measurable locallyFiniteOrZeroRealMeasure := by
  apply LocallyFiniteBorelObservation.measurable_of_measurable_underlying_measure
  have he (M : Measure ℝ) :
      (locallyFiniteOrZeroRealMeasure M).measure =
        ({N : Measure ℝ | IsLocallyFiniteMeasure N}).indicator id M := by
    by_cases h : IsLocallyFiniteMeasure M <;> simp [locallyFiniteOrZeroRealMeasure,h]
  change Measurable (fun M : Measure ℝ ↦ (locallyFiniteOrZeroRealMeasure M).measure)
  simp_rw [he]
  exact measurable_id.indicator measurableSet_isLocallyFiniteMeasure_real

def lineSwitchObservation (x : ℕ → ℂ) : LocallyFiniteBorelObservation ℝ :=
  locallyFiniteOrZeroRealMeasure (lineSwitchCountingMeasure x)

theorem measurable_lineSwitchObservation : Measurable lineSwitchObservation :=
  measurable_locallyFiniteOrZeroRealMeasure.comp (measurable_lineSwitchCountingMeasure measurable_pi_apply)

theorem lineSwitchObservation_measure_eq_count {x : ℕ → ℂ}
    (h0 : Injective (fun j ↦ dist (x j) (0 : ℂ)))
    (hF : IsLocallyFiniteMeasure (Measure.count.restrict (nearestTieTimes x))) :
    (lineSwitchObservation x).measure = Measure.count.restrict (nearestTieTimes x) := by
  have he : lineSwitchCountingMeasure x = Measure.count.restrict (nearestTieTimes x) := by
    rw [lineSwitchCountingMeasure,image_lineProperTiePairs_eq x h0]
  simp [lineSwitchObservation,he,locallyFiniteOrZeroRealMeasure,hF]

theorem isLocallyFiniteMeasure_map_sub_const {M : Measure ℝ} [IsLocallyFiniteMeasure M] (a : ℝ) :
    IsLocallyFiniteMeasure (M.map (fun t ↦ t-a)) := by
  let e := Homeomorph.subRight a
  refine ⟨fun t ↦ ?_⟩
  obtain ⟨S,hS,hOpen,hFin⟩ := M.exists_isOpen_measure_lt_top (e.symm t)
  have hSe : e ⁻¹' (e '' S) = S := preimage_image_eq _ e.injective
  have hO := e.isOpenMap S hOpen
  refine ⟨e '' S,hO.mem_nhds ⟨e.symm t,hS,e.apply_symm_apply _⟩,?_⟩
  change M.map e (e '' S) < ∞
  rw [Measure.map_apply e.continuous.measurable hO.measurableSet,hSe]
  exact hFin

def translateLineSwitchObservation (a : ℝ) (Q : LocallyFiniteBorelObservation ℝ) :
    LocallyFiniteBorelObservation ℝ :=
  ⟨Q.measure.map (fun t ↦ t-a),isLocallyFiniteMeasure_map_sub_const a⟩

theorem measurable_translateLineSwitchObservation (a : ℝ) :
    Measurable (translateLineSwitchObservation a) := by
  apply LocallyFiniteBorelObservation.measurable_of_measurable_underlying_measure
  exact (Measure.measurable_map _ (measurable_id.sub_const a)).comp
    LocallyFiniteBorelObservation.measurable_measure

theorem map_count_restrict_sub_const (a : ℝ) (E : Set ℝ) :
    (Measure.count.restrict E).map (fun t ↦ t-a) =
      Measure.count.restrict ((fun t ↦ t-a) '' E) := by
  exact map_count_restrict_of_injective
    (show Measurable (fun t : ℝ ↦ t-a) from measurable_id.sub_const a)
    (fun _ _ h ↦ sub_left_inj.mp h) E

theorem nearestTieTimes_translate (x : ℕ → ℂ) (a : ℝ) :
    nearestTieTimes (fun j ↦ x j-(a : ℂ)) = (fun t : ℝ ↦ t-a) '' nearestTieTimes x := by
  ext t
  constructor
  · rintro ⟨i,j,hij,hMin,hTie⟩
    have h : a+t-a = t := by ring
    refine ⟨a+t,⟨i,j,hij,?_,?_⟩,h⟩
    · intro k
      simpa only [dist_shift_to_real_center] using hMin k
    · simpa only [dist_shift_to_real_center] using hTie
  · rintro ⟨u,⟨i,j,hij,hMin,hTie⟩,rfl⟩
    refine ⟨i,j,hij,?_,?_⟩
    · intro k
      simpa only [dist_shift_to_real_center,add_sub_cancel] using hMin k
    · simpa only [dist_shift_to_real_center,add_sub_cancel] using hTie

namespace PlanarPoissonSample

def poissonLineSwitchObservation (p : State) : LocallyFiniteBorelObservation ℝ :=
  lineSwitchObservation (radialSpectralPoint p)

theorem measurable_poissonLineSwitchObservation : Measurable poissonLineSwitchObservation :=
  measurable_lineSwitchObservation.comp (measurable_pi_iff.mpr measurable_radialSpectralPoint)

theorem ae_poissonLineSwitchObservation_measure_eq_count :
    ∀ᵐ p ∂law, (poissonLineSwitchObservation p).measure =
      Measure.count.restrict (nearestTieTimes (radialSpectralPoint p)) := by
  filter_upwards [ae_distinct_radialSpectralPoint_distances 0,
    ae_tendsto_radialSpectralPoint_dist_atTop 0] with p h0 hE
  apply lineSwitchObservation_measure_eq_count h0
  have h := isLocallyFiniteMeasure_lineSwitchCountingMeasure (show
      Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop by simpa only [dist_zero_right] using hE)
  rwa [lineSwitchCountingMeasure,image_lineProperTiePairs_eq _ h0] at h

theorem ae_nearestTieTimes_translatedRadialSpectralPoint (a : ℝ) :
    ∀ᵐ p ∂law, nearestTieTimes (translatedRadialSpectralPoint (a : ℂ) p) =
      (fun t : ℝ ↦ t-a) '' nearestTieTimes (radialSpectralPoint p) := by
  filter_upwards [ae_distinct_radialSpectralPoint_distances (a : ℂ),
    ae_tendsto_radialSpectralPoint_dist_atTop (a : ℂ)] with p h0 hE
  let x := radialSpectralPoint p
  let s (j : ℕ) := dist (x j) (a : ℂ)
  let L := escapingSequenceRankLabel s
  let R := escapingSequenceRank s
  have hRL (j : ℕ) : R (L j) = j := escapingSequenceRank_rankLabel hE h0 j
  have hL : Bijective L :=
    ⟨fun i j h ↦ (hRL i).symm.trans ((congrArg R h).trans (hRL j)),
      fun j ↦ ⟨R j,escapingSequenceRank_injective hE h0 (hRL (R j))⟩⟩
  have hF : translatedRadialSpectralPoint (a : ℂ) p = (fun j : ℕ ↦ x j-(a : ℂ)) ∘ L := rfl
  rw [hF,← Equiv.coe_ofBijective L hL,nearestTieTimes_comp_equiv,nearestTieTimes_translate]

theorem ae_lineSwitchObservation_translatedRadialSpectralPoint (a : ℝ) :
    ∀ᵐ p ∂law, lineSwitchObservation (translatedRadialSpectralPoint (a : ℂ) p) =
      translateLineSwitchObservation a (poissonLineSwitchObservation p) := by
  have h0 := ae_translatedRadialSpectralPoint_of_ae a measurableSet_injective_originDistance
    (ae_distinct_radialSpectralPoint_distances 0)
  filter_upwards [h0,ae_nearestTieTimes_translatedRadialSpectralPoint a,
    ae_poissonLineSwitchObservation_measure_eq_count] with p h0 hT hOrig
  apply LocallyFiniteBorelObservation.ext_measure
  have he : (translateLineSwitchObservation a (poissonLineSwitchObservation p)).measure =
      Measure.count.restrict (nearestTieTimes (translatedRadialSpectralPoint (a : ℂ) p)) := by
    change ((poissonLineSwitchObservation p).measure.map (fun t ↦ t-a)) = _
    rw [hOrig,map_count_restrict_sub_const,hT]
  rw [he]
  exact lineSwitchObservation_measure_eq_count h0 (he ▸ inferInstance)

theorem map_law_translateLineSwitchObservation (a : ℝ) :
    (law.map poissonLineSwitchObservation).map (translateLineSwitchObservation a) =
      law.map poissonLineSwitchObservation := by
  have ha : Measurable (translatedRadialSpectralPoint (a : ℂ)) :=
    measurable_pi_iff.mpr (measurable_translatedRadialSpectralPoint (a : ℂ))
  have h0 : Measurable radialSpectralPoint := measurable_pi_iff.mpr measurable_radialSpectralPoint
  rw [Measure.map_map (measurable_translateLineSwitchObservation a) measurable_poissonLineSwitchObservation]
  calc
    _ = law.map (lineSwitchObservation ∘ translatedRadialSpectralPoint (a : ℂ)) :=
      Measure.map_congr ((ae_lineSwitchObservation_translatedRadialSpectralPoint a).mono fun _ h ↦ h.symm)
    _ = law.map poissonLineSwitchObservation := by
      rw [← Measure.map_map measurable_lineSwitchObservation ha,map_law_translatedRadialSpectralPoint,
        Measure.map_map measurable_lineSwitchObservation h0]
      rfl

end PlanarPoissonSample

end NHBandPoisson
