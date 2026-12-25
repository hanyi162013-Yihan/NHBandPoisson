module

public import NHBandPoisson.RingOpenOrderedSpectralCoupling
public import NHBandPoisson.PeriodicOrderedSpectralCountGeometry
public import NHBandPoisson.SphericalMaximumGumbel
public import NHBandPoisson.DiscreteObservationMismatch

/-! The ordered open-chain spectrum and any finite family of Borel
window counts have the same joint Poisson limit as the periodic ensemble. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 8800000 in
theorem tendsto_openOrderedSpectralCountGeometryLaw
    (hMatch : BulkRingOpenOrderedSpectralCoupling)
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {m : ℕ} {B : Fin m → Set ℂ} (hB : ∀ j, MeasurableSet (B j)) (hBb : ∀ j, Bornology.IsBounded (B j)) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ observationLaw (openMatrixLaw (W n) (L n))
      (measurable_periodicOrderedSpectralCountGeometry (s n) (z n) hB))
      atTop (𝓝 (observationLaw MarkedPoissonSample.law (measurable_poissonOrderedSpectralCountGeometry hB))) := by
  intro s
  let : PseudoMetricSpace (ℕ → ℂ) := pseudoMetrizableSpacePseudoMetric _
  let μ n := matrixLaw (W n) (L n)
  let F n := periodicOrderedSpectralCountGeometry (W := W n) (L := L n) (s n) (z n) B
  let K n := cutPeriodicWrap (W := W n) (ℓ := L n)
  let G n := F n ∘ K n
  have hK n := measurePreserving_cutPeriodicWrap (W n) (L n)
  have hF n : Measurable (F n) := measurable_periodicOrderedSpectralCountGeometry (s n) (z n) hB
  have hG n : Measurable (G n) := (hF n).comp (hK n).measurable
  have hRing := tendsto_periodicOrderedSpectralCountGeometryLaw hCoupling hδ hδ' W L hW hL hN hScale z hz hB hBb
  obtain ⟨P, hTarget, hSource, hAS⟩ := hMatch δ hδ hδ' W L hW hL hN hScale z hz
  let A := (PlanarPoissonSample.State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let T (p : A) := p.1.1
  let π (n : ℕ) (p : A) := p.2 n
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hπ 0).aemeasurable).mp ((hSource 0).symm ▸ inferInstance)
  have hCard : Tendsto (fun n ↦ Fintype.card (Site (W n) (L n))) atTop atTop := by
    simpa only [card_site] using hN
  have hDist : ∀ᵐ p ∂P,
      Tendsto (fun n ↦ dist (F n (π n p)).1 (G n (π n p)).1) atTop (𝓝 0) := by
    filter_upwards [hAS] with p hp
    have hGeom (b : Bool) : Tendsto (fun n ↦ periodicOrderedSpectralGeometry (s n) (z n) (cutPairView (π n p) b))
        atTop (𝓝 (PlanarPoissonSample.radialSpectralPoint (T p))) := by
      apply tendsto_pi_nhds.mpr
      intro q
      exact (tendsto_pi_nhds.mp (hp b) q).congr'
        ((hCard.eventually_gt_atTop q).mono fun n hn ↦
          (periodicOrderedSpectralGeometry_apply_eq_rankedUnfoldedBandSpectrum (s n) (z n) _ hn).symm)
    have h : Tendsto (fun n ↦ dist (F n (π n p)).1 (G n (π n p)).1) atTop
        (𝓝 (dist (PlanarPoissonSample.radialSpectralPoint (T p)) (PlanarPoissonSample.radialSpectralPoint (T p)))) :=
      (hGeom false).dist (hGeom true)
    simpa only [dist_self] using h
  have hNear (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x).1 (G n x).1}) atTop (𝓝 0) := by
    let D (n : ℕ) : Set (BandMatrix (W n) (L n)) := {x | ε < dist (F n x).1 (G n x).1}
    have hD n : MeasurableSet (D n) := measurableSet_lt measurable_const
      (((measurable_fst.comp (hF n)).dist (measurable_fst.comp (hG n))))
    have h := tendsto_measureReal_zero_of_ae_eventually_notMem P (fun n ↦ (hπ n).measurable (hD n))
      (hDist.mono fun p hp ↦ (hp.eventually (Iio_mem_nhds hε)).mono fun n hn ↦ not_lt_of_ge (le_of_lt hn))
    refine h.congr fun n ↦ ?_
    change P.real (π n ⁻¹' D n) = (μ n).real (D n)
    rw [← map_measureReal_apply (hπ n).measurable (hD n), (hπ n).map_eq]
  have hCounts : Tendsto (fun n ↦ (μ n).real {x | (F n x).2 ≠ (G n x).2}) atTop (𝓝 0) := by
    obtain ⟨c, hc, hν⟩ := hLower δ hδ hδ'
    have hU := cutPair_unfoldedWindowDisagreement_tendstoUniformlyOn hδ hδ' hc hν W L hW hL hN
      (singleCutBandwidthScale_of_poisson hN hScale) hB hBb
    have hV : Tendsto (fun n ↦ cutPairWindowDisagreement (W n) (L n) (s n) (z n) B) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε he] with n hn
      rw [dist_comm]
      exact hn (z n) (hz n)
    refine hV.congr fun n ↦ ?_
    unfold cutPairWindowDisagreement
    congr 1
    ext x
    change (∃ j, scaledBandWindowCount (s n) (z n) (B j) x ≠ scaledBandWindowCount (s n) (z n) (B j) (K n x)) ↔
      (fun j ↦ scaledBandWindowCount (s n) (z n) (B j) x) ≠
        (fun j ↦ scaledBandWindowCount (s n) (z n) (B j) (K n x))
    constructor
    · rintro ⟨j, hj⟩ hEq
      exact hj (congrFun hEq j)
    · intro hNe
      by_contra! hEq
      exact hNe (funext hEq)
  have hJoint (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x) (G n x)}) atTop (𝓝 0) := by
    have hS := (hNear ε hε).add hCounts
    rw [zero_add] at hS
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hS
    refine Eventually.of_forall fun n ↦ (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases hC : (F n x).2 = (G n x).2
    · apply Or.inl
      simpa [Prod.dist_eq, hC, not_lt_of_ge hε.le] using hx
    · exact Or.inr hC
  have h := tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hRing hJoint
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (μ n).map (F n ∘ K n) = (openMatrixLaw (W n) (L n)).map (F n)
  rw [← Measure.map_map (hF n) (hK n).measurable, (hK n).map_eq]

end NHBandPoisson
