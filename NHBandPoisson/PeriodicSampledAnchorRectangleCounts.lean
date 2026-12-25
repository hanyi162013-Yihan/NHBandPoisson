module

public import NHBandPoisson.PeriodicSampledAnchorProjection
public import NHBandPoisson.MarkedRectangleCountStability

/-! The spectral projection of the sampled-anchor process reads the
actual oriented spectral-location rectangle counts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

def periodicSampledAnchorRectangleCount (b : Bool) (s : ℝ) (z : ℂ) (B : Set ℂ) (T : Set ℝ)
    (p : FullAnchorInput W L) : ℕ :=
  markedVagueCount (orientedSpectralWindow b B T)
    (sampledAnchorSpectralProjection (periodicSampledAnchorProfileObservation s z p))

theorem measurable_periodicSampledAnchorRectangleCount (b : Bool) (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) {T : Set ℝ} (hT : MeasurableSet T) :
    Measurable (periodicSampledAnchorRectangleCount (W := W) (L := L) b s z B T) :=
  (measurable_markedVagueCount (measurableSet_orientedSpectralWindow b hB hT)).comp
    (continuous_sampledAnchorSpectralProjection.measurable.comp (measurable_periodicSampledAnchorProfileObservation s z))

def sampledAnchorAtoms (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) (i : OrientedLineLabels W L) :
    OrientedBarycenterPoint :=
  (i.1, (fullSampledRankObservation i.1 s z i.2 p).1)

theorem sampledAnchorSpectralProjection_eq_wholeOriented (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) :
    sampledAnchorSpectralProjection (periodicSampledAnchorProfileObservation s z p) =
      wholeOrientedObservation (sampledAnchorAtoms s z p) :=
  LocallyFiniteBorelObservation.mapProper_finite_ofAtoms isProperMap_sampledAnchorSpectralPoint _ _

theorem real_sampledAnchorSpectralProjection_eq_markedVagueCount (b : Bool) (s : ℝ) (z : ℂ)
    (p : FullAnchorInput W L) {B : Set ℂ} (hB : MeasurableSet B) {T : Set ℝ} (hT : MeasurableSet T) :
    (sampledAnchorSpectralProjection (periodicSampledAnchorProfileObservation s z p)).measure.real
      (orientedSpectralWindow b B T) = (periodicSampledAnchorRectangleCount b s z B T p : ℝ) := by
  unfold periodicSampledAnchorRectangleCount
  rw [sampledAnchorSpectralProjection_eq_wholeOriented]
  exact real_wholeOrientedObservation_eq_markedVagueCount _ (measurableSet_orientedSpectralWindow b hB hT)

theorem periodicSampledAnchorRectangleCount_eq_of_no_spectralPoints
    (b : Bool) (s : ℝ) (z : ℂ) (p : FullAnchorInput W L)
    {B C : Set ℂ} (hB : MeasurableSet B) (hC : MeasurableSet C) (T : Set ℝ)
    (hZero : scaledBandWindowCount s z (B ∆ C) p.1 = 0) :
    periodicSampledAnchorRectangleCount b s z B T p = periodicSampledAnchorRectangleCount b s z C T p := by
  let U := orientedSpectralWindow b (B ∆ C) univ
  let x := sampledAnchorAtoms s z p
  have hAvoid (i : OrientedLineLabels W L) : (x i).2.1 ∉ B ∆ C := by
    change (periodicNearestMarkedPoint false i.1 s z p.1 i.2.val).1 ∉ B ∆ C
    rw [periodicNearestMarkedPoint_eq_radialRankLineIndex, periodicLocationPoints_fst_eq_barycenter]
    exact periodicBarycenterAtoms_avoid s z p.1 hZero (i.1, periodicRadialRankLineIndex i.1 s z i.2 p.1)
  have hNull : (sampledAnchorSpectralProjection (periodicSampledAnchorProfileObservation s z p)).measure U = 0 := by
    rw [sampledAnchorSpectralProjection_eq_wholeOriented]
    change (∑ i : OrientedLineLabels W L, Measure.dirac (x i)) U = 0
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [Measure.dirac_apply' _ (measurableSet_orientedSpectralWindow b (hB.symmDiff hC) MeasurableSet.univ),
      indicator_of_notMem (show x i ∉ U from fun h ↦ hAvoid i h.2.1)]
  have he := measure_congr (measure_symmDiff_eq_zero_iff.mp
    (measure_mono_null (symmDiff_orientedSpectralWindow_subset b B C T) hNull))
  unfold periodicSampledAnchorRectangleCount markedVagueCount
  simp_rw [measureReal_def, he]

omit [NeZero L] in
theorem ae_eventually_sampledAnchorRectangleCounts_agree
    {W L : ℕ → ℕ} [∀ n, NeZero (L n)] (s : ℕ → ℝ) (z : ℕ → ℂ)
    (P : Measure (FullAnchorCouplingSpace W L))
    (hTarget : P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law)
    (hVague : ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))
      atTop (𝓝 (MarkedPoissonSample.sampledAnchorProfileConfiguration p.1.1)))
    (b : Bool) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hFrontB : volume (frontier B) = 0) {T : Set ℝ} (hT : MeasurableSet T) (hTb : Bornology.IsBounded T)
    (hFrontT : uniformBlockLocationLaw (frontier T) = 0) :
    ∀ᵐ p ∂P, ∀ᶠ n in atTop, periodicSampledAnchorRectangleCount b (s n) (z n) B T (p.2 n) =
      markedVagueCount (orientedSpectralWindow b B T) (MarkedPoissonSample.configuration p.1.1) := by
  let D := orientedSpectralWindow b B T
  have hD : MeasurableSet D := measurableSet_orientedSpectralWindow b hB hT
  have hτ : Measurable (fun p : FullAnchorCouplingSpace W L ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hNull := ae_of_ae_map hτ.aemeasurable
    (hTarget.symm ▸ MarkedPoissonSample.ae_frontier_markedRectangle_null b hFrontB hFrontT)
  filter_upwards [hVague, hNull] with p hp hFront
  have hP := continuous_sampledAnchorSpectralProjection.continuousAt.tendsto.comp hp
  rw [sampledAnchorSpectralProjection_poisson] at hP
  have h := (LocallyFiniteBorelObservation.continuousAt_windowMass hD
    (isCompact_closure_orientedSpectralWindow b hBb hTb) hFront).tendsto.comp hP
  change Tendsto (fun n ↦ (sampledAnchorSpectralProjection
    (periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))).measure.real D) atTop
    (𝓝 ((MarkedPoissonSample.configuration p.1.1).measure.real D)) at h
  have hR (n : ℕ) : (sampledAnchorSpectralProjection
      (periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))).measure.real D =
        (periodicSampledAnchorRectangleCount b (s n) (z n) B T (p.2 n) : ℝ) :=
    real_sampledAnchorSpectralProjection_eq_markedVagueCount b _ _ _ hB hT
  rw [MarkedPoissonSample.real_configuration_eq_markedVagueCount p.1.1 hD hBb (fun _ h ↦ h.2.1)] at h
  simp_rw [hR] at h
  exact eventually_eq_of_natCast_tendsto h

end NHBandPoisson
