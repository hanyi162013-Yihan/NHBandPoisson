module

public import NHBandPoisson.PhysicalBlockProfileWeakLaw
public import NHBandPoisson.IndependentBandEmpiricalPoisson

/-! The empirical law of full block-profile observations for
independent matrices converges to the same marked Poisson law. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace NHBandPoisson

theorem continuous_markedPoissonBlockProfileJointObservation :
    Continuous markedPoissonBlockProfileJointObservation :=
  MarkedPoissonSample.continuous_profileConfiguration.prodMk
    (MarkedPoissonSample.continuous_configuration.prodMk MarkedPoissonSample.continuous_configuration)

theorem wholeMarkedPoissonBlockProfileLaw_innerRegular :
    (wholeMarkedPoissonBlockProfileLaw : Measure BlockProfileJointObservation).InnerRegularWRT IsCompact IsOpen := by
  have : T2Space BlockProfileObservation := inferInstance
  let P : ProbabilityMeasure MarkedPoissonSample.State := ⟨MarkedPoissonSample.law, inferInstance⟩
  exact innerRegular_probabilityMeasure_map_continuous P continuous_markedPoissonBlockProfileJointObservation
    (innerRegularWRT_isCompact_isOpen _)

def BulkIndependentPhysicalBlockProfileEmpirical : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∀ᵐ A ∂independentBandMatrixLaw matrixLaw W L,
        Tendsto (fun n ↦ empiricalObservationLaw
          (fun k ↦ periodicBlockProfileJointObservation (s k) (z k) (A k)) n) atTop
          (𝓝 wholeMarkedPoissonBlockProfileLaw)

theorem bulkIndependentPhysicalBlockProfileEmpirical_of_weakLaw
    (hWeak : BulkPhysicalBlockProfileWeakLaw) : BulkIndependentPhysicalBlockProfileEmpirical := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  exact ae_tendsto_empirical_of_independentBandMatrixLaw matrixLaw W L
    (fun n ↦ periodicBlockProfileJointObservation (s n) (z n))
    (fun n ↦ measurable_periodicBlockProfileJointObservation (s n) (z n))
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz) wholeMarkedPoissonBlockProfileLaw_innerRegular

end NHBandPoisson
