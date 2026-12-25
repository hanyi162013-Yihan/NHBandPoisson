module

public import NHBandPoisson.PoissonLineSwitchIndependentWindows
public import NHBandPoisson.PoissonDiskObservationMixing

/-! Away from the Gaussian disk-void events, the switch observations
agree with independent disk readouts. This controls every Borel event. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 20000000 in
theorem abs_poissonLocalLineSwitchLaw_sub_pi_marginals_le {I : Type*} [Fintype I]
    (a r ρ : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hρ : ∀ i, 0 ≤ ρ i)
    (hDis : Pairwise (Disjoint on (fun i ↦ ball (a i : ℂ) (ρ i+2*r i))))
    {S : Set (I → Measure ℝ)} (hS : MeasurableSet S) :
    |(law.map (fun p i ↦ poissonLocalLineSwitchMeasure (a i) (r i) p)).real S -
       (Measure.pi (fun i ↦ law.map (poissonLocalLineSwitchMeasure (a i) (r i)))).real S| ≤
      2*∑ i, Real.exp (-(Real.pi*(ρ i)^2)) :=
  abs_poissonDiskObservationLaw_sub_pi_marginals_le a r ρ hρ
    (fun i ↦ poissonLocalLineSwitchMeasure (a i) (r i))
    (fun i ↦ finiteLocalLineSwitchMeasure (a i) (r i))
    (fun i ↦ measurable_poissonLocalLineSwitchMeasure (a i) (r i))
    (fun i ↦ measurable_finiteLocalLineSwitchMeasure (a i) (r i))
    (exists_poissonLocalLineSwitchMeasure_independentDiskCoupling a r ρ hr hρ hDis) hS

end NHBandPoisson.PlanarPoissonSample
