module

public import NHBandPoisson.PhysicalLocationWholeJointLaw
public import NHBandPoisson.WeakObservationAlmostSureCoupling

/-! The entire sequence of original matrix laws can be coupled with
one annular Poisson sample so both oriented location processes
converge vaguely almost surely. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

def BulkPeriodicWholeLocationAlmostSure : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure ((MarkedPoissonSample.State×ℝ)×(∀ n,BandMatrix (W n) (L n))),
        P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law ∧
          (∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P,
            Tendsto (fun n ↦ wholePeriodicBarycenterObservation (s n) (z n) (p.2 n))
              atTop (𝓝 (MarkedPoissonSample.configuration p.1.1)) ∧
            Tendsto (fun n ↦ wholePeriodicMaximizerObservation (s n) (z n) (p.2 n))
              atTop (𝓝 (MarkedPoissonSample.configuration p.1.1))

theorem bulkPeriodicWholeLocationAlmostSure_of_jointLaw
    (hJoint : BulkPeriodicWholeLocationJointLawLimit) : BulkPeriodicWholeLocationAlmostSure := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  let μ n := matrixLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  let A n (a : BandMatrix (W n) (L n)) : MarkedVagueSpectrum×MarkedVagueSpectrum :=
    (wholePeriodicBarycenterObservation (s n) (z n) a,wholePeriodicMaximizerObservation (s n) (z n) a)
  let Q := MarkedPoissonSample.configuration
  let Z (x : MarkedPoissonSample.State) : MarkedVagueSpectrum×MarkedVagueSpectrum := (Q x,Q x)
  have hA n : Measurable (A n) :=
    (measurable_wholePeriodicBarycenterObservation (s n) (z n)).prodMk
      (measurable_wholePeriodicMaximizerObservation (s n) (z n))
  have hZ : Measurable Z := MarkedPoissonSample.continuous_configuration.measurable.prodMk
    MarkedPoissonSample.continuous_configuration.measurable
  have hDiag : Measurable (fun p : MarkedVagueSpectrum ↦ (p,p)) := measurable_id.prodMk measurable_id
  have hEq : observationLaw ν hZ=diagonalWholeMarkedPoissonLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change ν.map Z=(ν.map Q).map (fun p : MarkedVagueSpectrum ↦ (p,p))
    rw [Measure.map_map hDiag MarkedPoissonSample.continuous_configuration.measurable]
    rfl
  have h : Tendsto (fun n ↦ observationLaw (μ n) (hA n)) atTop (𝓝 (observationLaw ν hZ)) := by
    rw [hEq]
    exact hJoint δ hδ hδ' W L hW hL hN hScale z hz
  have : TopologicalSpace.PseudoMetrizableSpace MarkedVagueSpectrum := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (MarkedVagueSpectrum×MarkedVagueSpectrum) :=
    TopologicalSpace.pseudoMetrizableSpace_prod
  have : SecondCountableTopology MarkedVagueSpectrum := inferInstance
  have : SecondCountableTopology (MarkedVagueSpectrum×MarkedVagueSpectrum) := inferInstance
  obtain ⟨P,hP,hMarg,hAS⟩ := exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA Z hZ h
  refine ⟨P,hP,hMarg,?_⟩
  filter_upwards [hAS] with p hp
  exact ⟨hp.fst_nhds,hp.snd_nhds⟩

end NHBandPoisson
