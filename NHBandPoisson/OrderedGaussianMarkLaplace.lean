module

public import NHBandPoisson.OrderedGaussianMarkKernel
public import NHBandPoisson.OrderedProfileMarkPointProcess

/-! The Laplace functional of the mixed marking law averages a product
of rank-specific Gaussian Laplace factors over the geometry and covariance. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Matrix.Norms.L2Operator CompactlySupported

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1800000 in
theorem integral_orderedProfileGaussianMarkLaplace_eq_rank_product
    (Q : ProbabilityMeasure (OrderedSampledAnchorProfiles × (ℕ → GaussianCovarianceCone I))) (left : Bool)
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles)
    (f : CompactLaplaceTest (AnchorDirectionPoint (EuclideanSpace ℝ I))) :
    (∫ y, (laplace (orderedProfileMarkPointProcess left y) f : ℝ)
      ∂(orderedRankGaussianMarkedLaw Q : Measure (OrderedSampledAnchorProfiles × (ℕ → EuclideanSpace ℝ I)))) =
      ∫ a, (∏' q : ℕ, ∫ u, Real.exp (-f.val (a.1 q left, u))
        ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (a.2 q).val)
        ∂(Q : Measure (OrderedSampledAnchorProfiles × (ℕ → GaussianCovarianceCone I))) := by
  let V := EuclideanSpace ℝ I
  let F (y : OrderedSampledAnchorProfiles × (ℕ → V)) := (laplace (orderedProfileMarkPointProcess left y) f : ℝ)
  have hF : Measurable F :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable.comp
      (measurable_orderedProfileMarkPointProcess left)
  have hInt : Integrable F (orderedRankGaussianMarkedLaw Q : Measure (OrderedSampledAnchorProfiles × (ℕ → V))) := by
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    exact ae_of_all _ fun y ↦ by
      have h := (laplace (orderedProfileMarkPointProcess left y) f).property
      change ‖(laplace (orderedProfileMarkPointProcess left y) f : ℝ)‖ ≤ 1
      rw [Real.norm_of_nonneg h.1]
      exact h.2
  rw [show (∫ y, (laplace (orderedProfileMarkPointProcess left y) f : ℝ)
    ∂(orderedRankGaussianMarkedLaw Q : Measure (OrderedSampledAnchorProfiles × (ℕ → V)))) = _ from
      integral_orderedRankGaussianMarkedLaw_eq_integral_fibre Q hF hInt]
  obtain ⟨r, hr⟩ := exists_spectral_bound_on_compactTest continuous_anchorDirectionSpectrum f.val
  apply integral_congr_ae
  filter_upwards [ae_escapes_orderedProfileMarkPoints_of_poisson_marginal left Q hQ] with a ha
  obtain ⟨N, hN⟩ := ha r
  let g (q : ℕ) (u : V) := Real.exp (-f.val (a.1 q left, u))
  have hg q : Measurable (g q) := ((f.val.continuous.comp (continuous_const.prodMk continuous_id)).neg.rexp).measurable
  have hZero (q : ℕ) (hq : N ≤ q) (u : V) : f.val (a.1 q left, u) = 0 :=
    hr _ (hN q hq).le
  have hLap (u : ℕ → V) : F (a.1, u) = ∏ q ∈ Finset.range N, g q (u q) := by
    let x := orderedProfileMarkPoints left (a.1, u)
    have hEsc : escapesSpectralBalls anchorDirectionSpectrum x := ha
    change Real.exp (-testIntegral f.val (orderedAtomObservation continuous_anchorDirectionSpectrum x)) = _
    rw [testIntegral_orderedAtomObservation_eq_prefix continuous_anchorDirectionSpectrum hEsc f.val N
      (fun q hq ↦ hZero q hq (u q)), ← Finset.sum_neg_distrib, Real.exp_sum]
    rfl
  rw [show (fun u ↦ F (a.1, u)) = (fun u ↦ ∏ q ∈ Finset.range N, g q (u q)) from funext hLap,
    integral_orderedRankGaussianFibre_prefix_prod _ _ hg]
  change _ = ∏' q : ℕ, ∫ u, g q u ∂multivariateGaussian (0 : V) (a.2 q).val
  rw [tprod_eq_prod (s := Finset.range N)]
  intro q hq
  have hn : N ≤ q := Nat.le_of_not_gt (fun ht ↦ hq (Finset.mem_range.mpr ht))
  simp [g, hZero q hn]

end NHBandPoisson
