module

public import NHBandPoisson.FiniteBackwardGapConvergence
public import NHBandPoisson.PoissonInternalBackwardGapLimit

/-! At each fixed unfolded length, internal gap observations from
both matrix spectra converge on the geometric switch coupling. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

def scaleBackwardGapObservation (r : ℝ) (M : FiniteBorelObservation ℝ≥0∞) :
    FiniteBorelObservation ℝ≥0∞ :=
  ⟨(1/r:ℝ).toNNReal • M.finiteMeasure⟩

theorem continuous_scaleBackwardGapObservation (r : ℝ) : Continuous (scaleBackwardGapObservation r) := by
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.isInducing.continuous_iff.mpr
  have hM : Continuous (fun M : FiniteBorelObservation ℝ≥0∞ ↦ M.finiteMeasure) :=
    FiniteBorelObservation.isEmbedding_finiteMeasure.continuous
  exact hM.const_smul (1/r:ℝ).toNNReal

def bandJointInternalBackwardGapEmpiricalObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) (v : Bool) : FiniteBorelObservation ℝ≥0∞ :=
  scaleBackwardGapObservation r (finiteObservationBackwardGapMarks
    (bandJointSegmentSwitchObservation s z r A v))

theorem measurable_bandJointInternalBackwardGapEmpiricalObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandJointInternalBackwardGapEmpiricalObservation (W := W) (L := L) s z r) :=
  measurable_pi_iff.mpr fun v ↦
    (continuous_scaleBackwardGapObservation r).measurable.comp
      (measurable_finiteObservationBackwardGapMarks.comp
        ((measurable_pi_apply v).comp (measurable_bandJointSegmentSwitchObservation s z r)))

def poissonInternalBackwardGapEmpiricalObservation (r : ℝ) (p : State) : FiniteBorelObservation ℝ≥0∞ :=
  ⟨poissonInternalBackwardGapEmpiricalMeasure r p⟩

theorem measurable_poissonInternalBackwardGapEmpiricalObservation (r : ℝ) :
    Measurable (poissonInternalBackwardGapEmpiricalObservation r) :=
  (continuous_scaleBackwardGapObservation r).measurable.comp
    (measurable_finiteObservationBackwardGapMarks.comp (measurable_poissonSegmentSwitchObservation r))

theorem ae_tendsto_poissonInternalBackwardGapEmpiricalObservation :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ poissonInternalBackwardGapEmpiricalObservation r p) atTop
      (𝓝 (⟨poissonBackwardGapIntensityFinite⟩ : FiniteBorelObservation ℝ≥0∞)) :=
  ae_tendsto_poissonInternalBackwardGapEmpiricalMeasure.mono fun _ hp ↦
    FiniteBorelObservation.isEmbedding_finiteMeasure.isInducing.tendsto_nhds_iff.mpr hp

set_option maxHeartbeats 10000000 in
theorem ae_bandInternalBackwardGapEmpiricalObservation_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂P, Tendsto (fun n ↦ bandJointInternalBackwardGapEmpiricalObservation (s n) (z n) r (p.2 n))
      atTop (𝓝 (fun _ : Bool ↦ poissonInternalBackwardGapEmpiricalObservation r p.1.1)) := by
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  filter_upwards [ae_bandGeometricSwitchTime_on_orderedCoupling W L s z hN P hTarget hAS hr,
    hτ.quasiMeasurePreserving.ae (ae_poissonSegmentSwitchObservation_counts_tieTimes r)]
    with p ⟨E,hE,T,F,hT,hInject,hNear,hTie⟩ hPa
  let : Fintype E := hE.fintype
  have hLimit : poissonSegmentSwitchObservation r p.1.1 = FiniteBorelObservation.ofAtoms Finset.univ T :=
    segmentSwitchObservation_eq_ofAtoms _ _ hInject (hPa.trans hT)
  apply tendsto_pi_nhds.mpr
  intro v
  change Tendsto (fun n ↦ scaleBackwardGapObservation r (finiteObservationBackwardGapMarks
    (bandSegmentSwitchObservation (s n) (z n) r (cutPairView (p.2 n) v)))) atTop
    (𝓝 (scaleBackwardGapObservation r (finiteObservationBackwardGapMarks (poissonSegmentSwitchObservation r p.1.1))))
  rw [hLimit]
  have h := (continuous_scaleBackwardGapObservation r).continuousAt.tendsto.comp
    (tendsto_finiteObservationBackwardGapMarks_ofAtoms hInject (hNear v))
  refine h.congr' ?_
  filter_upwards [hTie] with n hn
  let X := bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)
  have hFin : (nearestTieTimes X ∩ Ioo 0 r).Finite := (hn v).2.symm ▸ finite_range _
  have he : bandSegmentSwitchObservation (s n) (z n) r (cutPairView (p.2 n) v) =
      FiniteBorelObservation.ofAtoms Finset.univ (F n v) :=
    segmentSwitchObservation_eq_ofAtoms X r (hn v).1
      ((image_segmentProperTiePairs_eq_of_finite X r hFin).trans (hn v).2)
  simp only [Function.comp_apply,he]

end NHBandPoisson
