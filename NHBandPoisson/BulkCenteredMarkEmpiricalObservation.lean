module

public import NHBandPoisson.BulkAffineMarkedSwitchLaw
public import NHBandPoisson.BulkGeometricSwitchTimeTests
public import NHBandPoisson.FiniteObservationSingleAtom
public import NHBandPoisson.PoissonCenteredMarkEmpiricalLaw

/-! Centering both switch locations and projecting away arclength
gives the empirical displacement measure along a fixed unfolded segment. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

open PlanarPoissonSample

set_option synthInstance.maxSize 1024

def scaledCenteredSwitchObservation {Y : Type*} [MeasurableSpace Y] (r : ℝ)
    (g : SegmentSwitchMark → Y) (M : FiniteBorelObservation SegmentSwitchMark) : FiniteBorelObservation Y :=
  ⟨(1/r:ℝ).toNNReal • (M.finiteMeasure.map centeredSegmentSwitchMark).map g⟩

theorem continuous_scaledCenteredSwitchObservation {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (r : ℝ) {g : SegmentSwitchMark → Y} (hg : Continuous g) :
    Continuous (scaledCenteredSwitchObservation r g) := by
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.isInducing.continuous_iff.mpr
  exact ((FiniteMeasure.continuous_map hg).comp
    ((FiniteMeasure.continuous_map continuous_centeredSegmentSwitchMark).comp
      FiniteBorelObservation.isEmbedding_finiteMeasure.continuous)).const_smul (1/r:ℝ).toNNReal

def bandUnfoldedSegmentMarkObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) : FiniteBorelObservation SegmentSwitchMark :=
  let x := bandSegmentUnfoldedPoints s z A
  directedSegmentSwitchObservation x x r

def poissonUnfoldedSegmentMarkObservation (r : ℝ) (p : State) : FiniteBorelObservation SegmentSwitchMark :=
  let x := radialSpectralPoint p
  directedSegmentSwitchObservation x x r

theorem measurable_bandUnfoldedSegmentMarkObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandUnfoldedSegmentMarkObservation (W := W) (L := L) s z r) := by
  have hX (i : Fin (Fintype.card (Site W L))) :
      Measurable (fun A : BandMatrix W L ↦ bandSegmentUnfoldedPoints s z A i) :=
    (measurable_pi_apply i).comp (measurable_unfoldedRingEigenvalues s z)
  exact measurable_directedSegmentSwitchObservation hX hX r

theorem measurable_poissonUnfoldedSegmentMarkObservation (r : ℝ) :
    Measurable (poissonUnfoldedSegmentMarkObservation r) :=
  measurable_directedSegmentSwitchObservation measurable_radialSpectralPoint measurable_radialSpectralPoint r

def bandCenteredMarkEmpiricalObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) : FiniteBorelObservation (ℂ × ℂ) :=
  scaledCenteredSwitchObservation r Prod.snd (bandUnfoldedSegmentMarkObservation s z r A)

def poissonCenteredMarkEmpiricalObservation (r : ℝ) (p : State) : FiniteBorelObservation (ℂ × ℂ) :=
  scaledCenteredSwitchObservation r Prod.snd (poissonUnfoldedSegmentMarkObservation r p)

theorem measurable_bandCenteredMarkEmpiricalObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandCenteredMarkEmpiricalObservation (W := W) (L := L) s z r) :=
  (continuous_scaledCenteredSwitchObservation r continuous_snd).measurable.comp
    (measurable_bandUnfoldedSegmentMarkObservation s z r)

theorem measurable_poissonCenteredMarkEmpiricalObservation (r : ℝ) :
    Measurable (poissonCenteredMarkEmpiricalObservation r) :=
  (continuous_scaledCenteredSwitchObservation r continuous_snd).measurable.comp
    (measurable_poissonUnfoldedSegmentMarkObservation r)

theorem poisson_scaledCenteredSwitchObservation_finiteMeasure_eq {Y : Type*}
    [MeasurableSpace Y] {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop) (r : ℝ) (g : SegmentSwitchMark → Y) :
    (scaledCenteredSwitchObservation r g (poissonUnfoldedSegmentMarkObservation r p)).finiteMeasure =
      (1/r:ℝ).toNNReal • ((finiteOrZeroMeasure
        ((poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 r))).map g) := by
  let M := (poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 r)
  let x := radialSpectralPoint p
  have hM : ((centeredSegmentSwitchObservation x r).finiteMeasure : Measure SegmentSwitchMark) = M :=
    centeredSegmentSwitchObservation_measure_eq_restrict hP r
  have : IsFiniteMeasure M := hM ▸ inferInstance
  have he : (centeredSegmentSwitchObservation x r).finiteMeasure = finiteOrZeroMeasure M :=
    FiniteMeasure.toMeasure_injective ((finiteOrZeroMeasure_coe M).symm ▸ hM)
  exact congrArg (fun ν : FiniteMeasure SegmentSwitchMark ↦ (1/r:ℝ).toNNReal • ν.map g) he

theorem poissonCenteredMarkEmpiricalObservation_finiteMeasure_eq {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop) (r : ℝ) :
    (poissonCenteredMarkEmpiricalObservation r p).finiteMeasure = poissonCenteredMarkEmpiricalMeasure r p :=
  poisson_scaledCenteredSwitchObservation_finiteMeasure_eq hP r Prod.snd

theorem ae_tendsto_poissonCenteredMarkEmpiricalObservation :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ poissonCenteredMarkEmpiricalObservation r p) atTop
      (𝓝 (⟨poissonCenteredSwitchMarkIntensityFinite⟩ : FiniteBorelObservation (ℂ × ℂ))) := by
  filter_upwards [ae_tendsto_poissonCenteredMarkEmpiricalMeasure,ae_tendsto_radialSpectralPoint_dist_atTop 0]
    with p hp hP
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.isInducing.tendsto_nhds_iff.mpr
  apply hp.congr
  intro r
  exact (poissonCenteredMarkEmpiricalObservation_finiteMeasure_eq
    (by simpa only [dist_zero_right] using hP) r).symm

set_option maxHeartbeats 18000000 in
theorem ae_bandUnfoldedSegmentMarkObservation_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂P, Tendsto (fun n v ↦ bandUnfoldedSegmentMarkObservation (s n) (z n) r (cutPairView (p.2 n) v))
        atTop (𝓝 (fun _ : Bool ↦ poissonUnfoldedSegmentMarkObservation r p.1.1)) ∧
      ∀ᶠ n in atTop, ∀ v : Bool,
        (bandUnfoldedSegmentMarkObservation (s n) (z n) r (cutPairView (p.2 n) v)).finiteMeasure.mass =
          (poissonUnfoldedSegmentMarkObservation r p.1.1).finiteMeasure.mass ∧
        (bandUnfoldedSegmentMarkObservation (s n) (z n) r (cutPairView (p.2 n) v)).finiteMeasure.mass =
          ((bandSegmentTieTimes (s n) (z n) r (cutPairView (p.2 n) v)).ncard : ℝ≥0) := by
  filter_upwards [ae_bandMovingAffineMarkedSwitches_on_orderedCoupling W L s z hN P hTarget hAS
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ r) (fun _ ↦ by simp) (fun _ ↦ hr)
    0 1 (by simp) hr tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds]
    with p ⟨E,hE,T,F,_,hT,hInj,hNear,hEventually⟩
  let : Fintype E := hE.fintype
  let x := radialSpectralPoint p.1.1
  have hLimit : directedSegmentSwitchObservation x x r = FiniteBorelObservation.ofAtoms Finset.univ T :=
    directedSegmentSwitchObservation_eq_ofAtoms x x r hInj.of_comp
      (by simpa only [affineDirectedSegmentSwitchMarks,inv_one,sub_zero,one_mul] using hT)
  have hExact : ∀ᶠ n in atTop, ∀ v : Bool,
      bandUnfoldedSegmentMarkObservation (s n) (z n) r (cutPairView (p.2 n) v) =
        FiniteBorelObservation.ofAtoms Finset.univ (F n v) := by
    filter_upwards [hEventually] with n hn v
    let y := bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)
    exact directedSegmentSwitchObservation_eq_ofAtoms y y r (hn v).1.of_comp
      (by simpa only [affineDirectedSegmentSwitchMarks,inv_one,sub_zero,one_mul] using (hn v).2.2)
  refine ⟨tendsto_pi_nhds.mpr fun v ↦ ?_,?_⟩
  · have hConv := (FiniteBorelObservation.continuous_ofAtoms (X := SegmentSwitchMark)
        (Finset.univ : Finset E)).continuousAt.tendsto.comp (hNear v)
    change Tendsto (fun n ↦ bandUnfoldedSegmentMarkObservation (s n) (z n) r (cutPairView (p.2 n) v))
      atTop (𝓝 (directedSegmentSwitchObservation x x r))
    rw [hLimit]
    exact hConv.congr' (hExact.mono fun n hn ↦ (hn v).symm)
  · filter_upwards [hExact,hEventually] with n hn hTie v
    rw [hn v,FiniteBorelObservation.ofAtoms_mass]
    constructor
    · rw [poissonUnfoldedSegmentMarkObservation,hLimit,FiniteBorelObservation.ofAtoms_mass]
    · have he : bandSegmentTieTimes (s n) (z n) r (cutPairView (p.2 n) v) = range (Prod.fst ∘ F n v) := by
        simpa only [bandAffineSegmentTieTimes,affineNearestTieTimes_zero_one,bandSegmentTieTimes] using (hTie v).2.1
      rw [he,ncard_range_of_injective (hTie v).1,Nat.card_eq_fintype_card,Fintype.card]

set_option maxHeartbeats 18000000 in
theorem ae_bandUnfoldedSegmentMarkObservation_postprocess_on_orderedCoupling
    {Y : Type*} [TopologicalSpace Y]
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    {r : ℝ} (hr : 0 < r) (G : FiniteBorelObservation SegmentSwitchMark → Y) (hG : Continuous G) :
    ∀ᵐ p ∂P, Tendsto (fun n v ↦ G (bandUnfoldedSegmentMarkObservation (s n) (z n) r (cutPairView (p.2 n) v)))
      atTop (𝓝 (fun _ : Bool ↦ G (poissonUnfoldedSegmentMarkObservation r p.1.1))) := by
  filter_upwards [ae_bandUnfoldedSegmentMarkObservation_on_orderedCoupling W L s z hN P hTarget hAS hr] with p hp
  exact tendsto_pi_nhds.mpr fun v ↦ hG.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hp.1 v)

theorem ae_bandCenteredMarkEmpiricalObservation_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂P, Tendsto (fun n v ↦ bandCenteredMarkEmpiricalObservation (s n) (z n) r (cutPairView (p.2 n) v))
      atTop (𝓝 (fun _ : Bool ↦ poissonCenteredMarkEmpiricalObservation r p.1.1)) :=
  ae_bandUnfoldedSegmentMarkObservation_postprocess_on_orderedCoupling W L s z hN P hTarget hAS hr
    (scaledCenteredSwitchObservation r Prod.snd) (continuous_scaledCenteredSwitchObservation r continuous_snd)

end NHBandPoisson
