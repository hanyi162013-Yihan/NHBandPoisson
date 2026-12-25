module

public import NHBandPoisson.PoissonCenteredSwitchLocality
public import NHBandPoisson.PoissonLineSwitchSeparation

/-! The Gaussian separation estimate holds for the full marked
switch measures, including both adjacent point displacements. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

theorem abs_poissonLocalCenteredSwitchLaw_sub_pi_marginals_le {I : Type*} [Fintype I]
    (a r ρ : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hρ : ∀ i, 0 ≤ ρ i)
    (hDis : Pairwise (Disjoint on (fun i ↦ ball (a i:ℂ) (ρ i+2*r i))))
    {S : Set (I → Measure SegmentSwitchMark)} (hS : MeasurableSet S) :
    |(law.map (fun p i ↦ poissonLocalCenteredSwitchMeasure (a i) (r i) p)).real S -
      (Measure.pi (fun i ↦ law.map (poissonLocalCenteredSwitchMeasure (a i) (r i)))).real S| ≤
      2*∑ i, Real.exp (-(Real.pi*(ρ i)^2)) :=
  abs_poissonDiskObservationLaw_sub_pi_marginals_le a r ρ hρ
    (fun i ↦ poissonLocalCenteredSwitchMeasure (a i) (r i))
    (fun i ↦ finiteLocalCenteredSwitchMeasure (a i) (r i))
    (fun i ↦ measurable_poissonLocalCenteredSwitchMeasure (a i) (r i))
    (fun i ↦ measurable_finiteLocalCenteredSwitchMeasure (a i) (r i))
    (exists_poissonLocalCenteredSwitchMeasure_independentDiskCoupling a r ρ hr hDis) hS

theorem abs_poissonLocalCenteredSwitchLaw_sub_pi_marginals_le_of_sep {I : Type*} [Fintype I]
    (a r : I → ℝ) {R d : ℝ} (hR : 0 ≤ R) (hd : 8*R ≤ d)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R)
    (hSep : ∀ i j, i ≠ j → d ≤ dist (a i) (a j))
    {S : Set (I → Measure SegmentSwitchMark)} (hS : MeasurableSet S) :
    |(law.map (fun p i ↦ poissonLocalCenteredSwitchMeasure (a i) (r i) p)).real S -
      (Measure.pi (fun i ↦ law.map (poissonLocalCenteredSwitchMeasure (a i) (r i)))).real S| ≤
      2*(Fintype.card I : ℝ)*Real.exp (-(Real.pi*d^2/16)) := by
  let ρ (_ : I) := d/4
  have hρ (i : I) : 0 ≤ ρ i := by dsimp only [ρ]; linarith
  have hDis : Pairwise (Disjoint on (fun i ↦ ball (a i:ℂ) (ρ i+2*r i))) :=
    pairwise_disjoint_switchDisks_of_sep a r hd (fun i ↦ (hr i).2) hSep
  have h := abs_poissonLocalCenteredSwitchLaw_sub_pi_marginals_le a r ρ (fun i ↦ (hr i).1) hρ hDis hS
  refine h.trans_eq ?_
  simp only [ρ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : -(Real.pi*(d/4)^2) = -(Real.pi*d^2/16) := by ring
  rw [he,mul_assoc]

end NHBandPoisson.PlanarPoissonSample
