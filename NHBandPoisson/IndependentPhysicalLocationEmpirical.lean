module

public import NHBandPoisson.PhysicalLocationWholeJointLaw
public import NHBandPoisson.IndependentBandEmpiricalPoisson

/-! For independent matrices, the empirical law of the joint
whole-plane location observations converges almost surely. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

def BulkIndependentPhysicalLocationEmpirical : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      ∀ᵐ A ∂independentBandMatrixLaw matrixLaw W L,
        Tendsto (fun n ↦ empiricalObservationLaw (fun k ↦
          (wholePeriodicBarycenterObservation (s k) (z k) (A k),
            wholePeriodicMaximizerObservation (s k) (z k) (A k))) n) atTop
          (𝓝 diagonalWholeMarkedPoissonLaw)

theorem bulkIndependentPhysicalLocationEmpirical_of_jointLaw
    (hJoint : BulkPeriodicWholeLocationJointLawLimit) : BulkIndependentPhysicalLocationEmpirical := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  let F n (a : BandMatrix (W n) (L n)) :=
    (wholePeriodicBarycenterObservation (s n) (z n) a,wholePeriodicMaximizerObservation (s n) (z n) a)
  have hF n : Measurable (F n) :=
    (measurable_wholePeriodicBarycenterObservation (s n) (z n)).prodMk
      (measurable_wholePeriodicMaximizerObservation (s n) (z n))
  have : TopologicalSpace.PseudoMetrizableSpace MarkedVagueSpectrum := inferInstance
  have : TopologicalSpace.MetrizableSpace MarkedVagueSpectrum := inferInstance
  have : TopologicalSpace.MetrizableSpace (MarkedVagueSpectrum×MarkedVagueSpectrum) :=
    TopologicalSpace.metrizableSpace_prod
  have : SecondCountableTopology MarkedVagueSpectrum := inferInstance
  have : SecondCountableTopology (MarkedVagueSpectrum×MarkedVagueSpectrum) := inferInstance
  exact ae_tendsto_empirical_of_independentBandMatrixLaw matrixLaw W L F hF
    (hJoint δ hδ hδ' W L hW hL hN hScale z hz) diagonalWholeMarkedPoissonLaw_innerRegular

end NHBandPoisson
