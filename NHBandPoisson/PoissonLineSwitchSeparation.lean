module

public import NHBandPoisson.PoissonLineSwitchMixing

/-! A finite family of real intervals separated by distance `d`
has Gaussian error in its approximation by independent switch measures. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem pairwise_disjoint_switchDisks_of_sep {I : Type*} (a r : I → ℝ)
    {R d : ℝ} (hd : 8*R ≤ d) (hr : ∀ i, r i ≤ R)
    (hSep : ∀ i j, i ≠ j → d ≤ dist (a i) (a j)) :
    Pairwise (Disjoint on (fun i ↦ ball (a i:ℂ) (d/4+2*r i))) := by
  intro i j hij
  apply disjoint_left.mpr
  intro z hi hj
  have hi' := mem_ball.mp hi
  have hj' := mem_ball.mp hj
  have hT := dist_triangle (a i:ℂ) z (a j:ℂ)
  rw [dist_comm (a i:ℂ) z,Complex.isometry_ofReal.dist_eq] at hT
  have h := hSep i j hij
  linarith [hr i,hr j]

theorem abs_poissonLocalLineSwitchLaw_sub_pi_marginals_le_of_sep {I : Type*} [Fintype I]
    (a r : I → ℝ) {R d : ℝ} (hR : 0 ≤ R) (hd : 8*R ≤ d)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R)
    (hSep : ∀ i j, i ≠ j → d ≤ dist (a i) (a j))
    {S : Set (I → Measure ℝ)} (hS : MeasurableSet S) :
    |(law.map (fun p i ↦ poissonLocalLineSwitchMeasure (a i) (r i) p)).real S -
      (Measure.pi (fun i ↦ law.map (poissonLocalLineSwitchMeasure (a i) (r i)))).real S| ≤
      2*(Fintype.card I : ℝ)*Real.exp (-(Real.pi*d^2/16)) := by
  let ρ (_ : I) := d/4
  have hρ (i : I) : 0 ≤ ρ i := by dsimp only [ρ]; linarith
  have hDis : Pairwise (Disjoint on (fun i ↦ ball (a i:ℂ) (ρ i+2*r i))) :=
    pairwise_disjoint_switchDisks_of_sep a r hd (fun i ↦ (hr i).2) hSep
  have h := abs_poissonLocalLineSwitchLaw_sub_pi_marginals_le a r ρ (fun i ↦ (hr i).1) hρ hDis hS
  refine h.trans_eq ?_
  simp only [ρ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : -(Real.pi*(d/4)^2) = -(Real.pi*d^2/16) := by ring
  rw [he,mul_assoc]

end NHBandPoisson.PlanarPoissonSample
