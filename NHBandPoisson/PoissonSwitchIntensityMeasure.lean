module

public import NHBandPoisson.SegmentProperTiePairs
public import NHBandPoisson.PoissonSegmentTripleTieNull
public import NHBandPoisson.PoissonGeometricRealIntervalCount

/-! The expected counting measure of Poisson switch times is
constructed by summing the contributions of proper nearest pairs. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def segmentTiePairEvent (r : ℝ) (ij : ℕ × ℕ) : Set State :=
  {p | ij ∈ segmentProperTiePairs (radialSpectralPoint p) r}

theorem measurableSet_segmentTiePairEvent (r : ℝ) (ij : ℕ × ℕ) :
    MeasurableSet (segmentTiePairEvent r ij) :=
  measurableSet_mem_segmentProperTiePairs measurable_radialSpectralPoint r ij

def expectedPoissonSegmentSwitchMeasure (r : ℝ) : Measure ℝ :=
  Measure.sum (fun ij : ℕ × ℕ ↦
    (law.restrict (segmentTiePairEvent r ij)).map (fun p ↦ segmentPairTime (radialSpectralPoint p) ij))

set_option maxHeartbeats 12000000 in
theorem ae_ncard_segmentNearestTieTimes_inter {r : ℝ} (hr : 0 ≤ r) (B : Set ℝ) :
    ∀ᵐ p ∂law, ((segmentNearestTieTimes r p ∩ B).ncard : ℝ≥0∞) =
      ∑' ij : ℕ × ℕ, (segmentTiePairEvent r ij ∩
        (fun p ↦ segmentPairTime (radialSpectralPoint p) ij) ⁻¹' B).indicator (fun _ ↦ 1) p := by
  let E (ij : ℕ × ℕ) := segmentTiePairEvent r ij
  let F (ij : ℕ × ℕ) (p : State) := segmentPairTime (radialSpectralPoint p) ij
  let H (ij : ℕ × ℕ) := (E ij ∩ F ij ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞))
  change ∀ᵐ p ∂law, _ = ∑' ij, H ij p
  filter_upwards [ae_distinct_radialSpectralPoint_distances 0,ae_no_tripleEqualDistance_on_segment r,
    ae_segmentNearestTieTimes_finite hr] with p h0 hTriple hFin
  let x := radialSpectralPoint p
  let K := segmentNearestTieTimes r p ∩ B
  let A : Set (ℕ × ℕ) := segmentProperTiePairs x r ∩ (segmentPairTime x) ⁻¹' B
  have hBij := bijOn_segmentPairTime x r h0 hTriple
  have hBijection : BijOn (segmentPairTime x) A K := by
    refine ⟨fun ij h ↦ ⟨hBij.mapsTo h.1,h.2⟩,hBij.injOn.mono inter_subset_left,?_⟩
    intro t ht
    obtain ⟨ij,hij,he⟩ := hBij.surjOn ht.1
    refine ⟨ij,⟨hij,?_⟩,he⟩
    change segmentPairTime x ij ∈ B
    rw [he]
    exact ht.2
  have hFinite : K.Finite := hFin.inter_of_left _
  symm
  calc
    (∑' ij, H ij p) = ∑' ij, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ij := by
      apply tsum_congr
      intro ij
      change (E ij ∩ F ij ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p = _
      by_cases h : ij ∈ A
      · have h' : p ∈ E ij ∩ F ij ⁻¹' B := h
        rw [indicator_of_mem h',indicator_of_mem h]
      · have h' : p ∉ E ij ∩ F ij ⁻¹' B := h
        rw [indicator_of_notMem h',indicator_of_notMem h]
    _ = ∑' _ : A, (1 : ℝ≥0∞) := (tsum_subtype A (fun _ ↦ (1 : ℝ≥0∞))).symm
    _ = (A.encard : ℝ≥0∞) := ENNReal.tsum_set_one A
    _ = (K.encard : ℝ≥0∞) := by rw [encard_congr hBijection.equiv]
    _ = (K.ncard : ℝ≥0∞) := by rw [← hFinite.cast_ncard_eq]; simp

theorem aemeasurable_ncard_segmentNearestTieTimes_inter {r : ℝ} (hr : 0 ≤ r)
    {B : Set ℝ} (hB : MeasurableSet B) :
    AEMeasurable (fun p ↦ ((segmentNearestTieTimes r p ∩ B).ncard : ℝ≥0∞)) law := by
  refine (Measurable.tsum ?_).aemeasurable.congr ((ae_ncard_segmentNearestTieTimes_inter hr B).mono (fun _ h ↦ h.symm))
  intro ij
  exact measurable_const.indicator ((measurableSet_segmentTiePairEvent r ij).inter
    (measurable_segmentPairTime measurable_radialSpectralPoint ij hB))

set_option maxHeartbeats 12000000 in
theorem expectedPoissonSegmentSwitchMeasure_apply {r : ℝ} (hr : 0 ≤ r) {B : Set ℝ} (hB : MeasurableSet B) :
    expectedPoissonSegmentSwitchMeasure r B =
      ∫⁻ p, (((segmentNearestTieTimes r p ∩ B).ncard : ℕ) : ℝ≥0∞) ∂law := by
  let E (ij : ℕ × ℕ) := segmentTiePairEvent r ij
  let F (ij : ℕ × ℕ) (p : State) := segmentPairTime (radialSpectralPoint p) ij
  let H (ij : ℕ × ℕ) := (E ij ∩ F ij ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hF (ij : ℕ × ℕ) : Measurable (F ij) :=
    measurable_segmentPairTime measurable_radialSpectralPoint ij
  have hE (ij : ℕ × ℕ) : MeasurableSet (E ij) := measurableSet_segmentTiePairEvent r ij
  have hH (ij : ℕ × ℕ) : Measurable (H ij) := measurable_const.indicator ((hE ij).inter (hF ij hB))
  have hCount : ∀ᵐ p ∂law, ((segmentNearestTieTimes r p ∩ B).ncard : ℝ≥0∞) = ∑' ij, H ij p :=
    ae_ncard_segmentNearestTieTimes_inter hr B
  change Measure.sum (fun ij ↦ (law.restrict (E ij)).map (F ij)) B = _
  rw [Measure.sum_apply _ hB,lintegral_congr_ae hCount,lintegral_tsum (fun ij ↦ (hH ij).aemeasurable)]
  apply tsum_congr
  intro ij
  unfold H
  rw [Measure.map_apply (hF ij) hB,Measure.restrict_apply (hF ij hB),lintegral_indicator ((hE ij).inter (hF ij hB)),
    lintegral_const,one_mul,Measure.restrict_apply_univ,inter_comm]

end NHBandPoisson.PlanarPoissonSample
