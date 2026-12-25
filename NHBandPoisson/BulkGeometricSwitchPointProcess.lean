module

public import NHBandPoisson.SwitchMeasureFiniteEnumeration
public import NHBandPoisson.BulkGeometricSwitchTimeCoupling
public import NHBandPoisson.PoissonSegmentTripleTieNull
public import NHBandPoisson.WeakObservationLawStability

/-! The actual switch point processes of the periodic matrix and its
open cut converge jointly to the same Poisson-induced switch process. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def poissonSegmentSwitchObservation (r : ℝ) (p : State) : FiniteBorelObservation ℝ :=
  segmentSwitchObservation (radialSpectralPoint p) r

theorem measurable_poissonSegmentSwitchObservation (r : ℝ) :
    Measurable (poissonSegmentSwitchObservation r) :=
  measurable_segmentSwitchObservation measurable_radialSpectralPoint r

def bandSegmentSwitchObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) : FiniteBorelObservation ℝ :=
  segmentSwitchObservation (bandSegmentUnfoldedPoints s z A) r

theorem measurable_bandSegmentSwitchObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandSegmentSwitchObservation (W := W) (L := L) s z r) :=
  measurable_segmentSwitchObservation
    (fun i ↦ (measurable_pi_apply i).comp (measurable_unfoldedRingEigenvalues s z)) r

def bandJointSegmentSwitchObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) (v : Bool) : FiniteBorelObservation ℝ :=
  bandSegmentSwitchObservation s z r (cutPairView A v)

theorem measurable_bandJointSegmentSwitchObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandJointSegmentSwitchObservation (W := W) (L := L) s z r) :=
  measurable_pi_iff.mpr (fun v ↦
    (measurable_bandSegmentSwitchObservation s z r).comp (measurable_cutPairView W L v))

theorem ae_poissonSegmentSwitchObservation_counts_tieTimes (r : ℝ) :
    ∀ᵐ p ∂law, segmentPairTime (radialSpectralPoint p) '' segmentProperTiePairs (radialSpectralPoint p) r =
      segmentNearestTieTimes r p := by
  filter_upwards [ae_distinct_radialSpectralPoint_distances 0,ae_no_tripleEqualDistance_on_segment r]
    with p h0 hTriple
  exact (bijOn_segmentPairTime (radialSpectralPoint p) r h0 hTriple).image_eq

set_option maxHeartbeats 12000000 in
theorem exists_bandGeometricSwitchPointProcessCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, Tendsto (fun n ↦ bandJointSegmentSwitchObservation (s n) (z n) r (p.2 n))
        atTop (𝓝 (fun _ : Bool ↦ poissonSegmentSwitchObservation r p.1.1)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hGeom⟩ :=
    exists_bandGeometricSwitchTimeCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hr
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨P,hTarget,hSource,?_⟩
  filter_upwards [hGeom,hτ.quasiMeasurePreserving.ae (ae_poissonSegmentSwitchObservation_counts_tieTimes r)] with p
    ⟨E,hE,T,F,hT,hInject,hNear,hTie⟩ hPa
  let : Fintype E := hE.fintype
  have hLimit : poissonSegmentSwitchObservation r p.1.1 = FiniteBorelObservation.ofAtoms Finset.univ T :=
    segmentSwitchObservation_eq_ofAtoms _ _ hInject (hPa.trans hT)
  apply tendsto_pi_nhds.mpr
  intro v
  rw [hLimit]
  have hConv :=
    (FiniteBorelObservation.continuous_ofAtoms (X := ℝ) (Finset.univ : Finset E)).continuousAt.tendsto.comp (hNear v)
  refine hConv.congr' ?_
  filter_upwards [hTie] with n h
  let X := bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)
  have hFinite : (nearestTieTimes X ∩ Ioo 0 r).Finite := (h v).2.symm ▸ finite_range _
  exact (segmentSwitchObservation_eq_ofAtoms X r (h v).1
    ((image_segmentProperTiePairs_eq_of_finite X r hFinite).trans (h v).2)).symm

def bandJointSegmentSwitchLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    ProbabilityMeasure (Bool → FiniteBorelObservation ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointSegmentSwitchObservation s z r)

def poissonDiagonalSegmentSwitchLaw (r : ℝ) :
    ProbabilityMeasure (Bool → FiniteBorelObservation ℝ) :=
  observationLaw law (measurable_pi_iff.mpr fun _ ↦ measurable_poissonSegmentSwitchObservation r)

set_option maxHeartbeats 12000000 in
theorem tendsto_bandJointSegmentSwitchLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ bandJointSegmentSwitchLaw (W := W n) (L := L n) (s n) (z n) r)
      atTop (𝓝 (poissonDiagonalSegmentSwitchLaw r)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hGeom⟩ :=
    exists_bandGeometricSwitchPointProcessCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hr
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : Ω) := p.2 n
  let τ (p : Ω) := p.1.1
  have hπ (n : ℕ) : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hτLaw : P.map τ = law := by
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hτLaw.symm ▸ inferInstance)
  let X (n : ℕ) := bandJointSegmentSwitchObservation (W := W n) (L := L n) (s n) (z n) r
  let F (p : State) (_ : Bool) := poissonSegmentSwitchObservation r p
  have hX (n : ℕ) : Measurable (X n) := measurable_bandJointSegmentSwitchObservation (s n) (z n) r
  have hF : Measurable F := measurable_pi_iff.mpr fun _ ↦ measurable_poissonSegmentSwitchObservation r
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hX n).comp (hπ n)) (hF.comp hτ) hGeom
  have hTo : observationLaw P (hF.comp hτ) = poissonDiagonalSegmentSwitchLaw r := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (F ∘ τ) = law.map F
    rw [← Measure.map_map hF hτ,hτLaw]
  rw [hTo] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (X n ∘ π n) = (matrixLaw (W n) (L n)).map (X n)
  rw [← Measure.map_map (hX n) (hπ n),hSource]

end NHBandPoisson
