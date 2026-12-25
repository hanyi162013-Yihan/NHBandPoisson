module

public import ExpandedMovingLaplaceError
public import NHBandPoisson.PoissonWindowCountLimit

/-! Weak convergence and a uniform local first-moment bound imply
Laplace convergence for Borel tests at the chosen physical scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson
namespace ExpandedBorelLaplace

theorem tendsto_at_intensity {W L : ℕ → ℕ}
    (μ : ∀ n, Measure (BandMatrix (W n) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ℕ → ℝ) (z : ℕ → ℂ) (p : Ioi (0:ℝ))
    (hWeak : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n) (s n) (z n))
      atTop (𝓝 (proportionalPlanarPoissonLaw p)))
    (hCount : ∀ R > 0, ∀ᶠ n in atTop, ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      |(∫ A, (scaledBandWindowCount (s n) (z n) U A : ℝ) ∂μ n) - (p:ℝ) * volume.real U| ≤
        (p:ℝ) * volume.real U)
    {f : ℂ → ℝ} (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    (hf₀ : ∀ w, 0 ≤ f w) :
    Tendsto (fun n ↦ ∫ A, Real.exp (-(∑ j, f ((s n:ℂ) * (orderedEigenvalues A j - z n)))) ∂μ n)
      atTop (𝓝 (intensityLaplace (p:ℝ) f)) := by
  have hp : 0 < (p:ℝ) := p.property
  have hfc : HasCompactSupport f := hb.isCompact_closure
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hgc,hg₀,hg'⟩ := exists_approximation hf hfc hf₀
    (show 0 < (ε/4)/(p:ℝ) by positivity)
  have hE : (p:ℝ) * ∫ x, discrepancy f g x ≤ ε/4 := (le_div_iff₀' hp).mp hg'
  obtain ⟨R,hR,hK⟩ := (discrepancy_compact hfc hgc).isBounded.subset_ball_lt 0 (0:ℂ)
  have hL := (intensity_error hp hf hg.measurable hfc hgc hf₀ hg₀).trans hE
  rw [dist_comm] at hL
  have ht := continuous_laplace_of_weak μ s z p hWeak hg hgc hg₀
  filter_upwards [hCount R hR,Metric.tendsto_nhds.mp ht (ε/4) (by positivity)] with n hn h
  have he := integral_error_at_intensity (μ n) (measurable_unfoldedRingEigenvalues (s n) (z n))
    hp hf hg.measurable hfc hgc hf₀ hg₀ (hK.trans ball_subset_closedBall) (by
      intro U hU hs
      have hh := hn U hU hs
      simp_rw [scaledBandWindowCount_cast_eq_sum] at hh
      exact hh)
  refine (dist_triangle _ (∫ A, Real.exp (-(∑ j, g ((s n:ℂ) * (orderedEigenvalues A j - z n))))
    ∂μ n) _).trans_lt ?_
  refine (add_le_add he (dist_triangle _ (intensityLaplace (p:ℝ) g) _)).trans_lt ?_
  linarith only [h,hL,hE]

end ExpandedBorelLaplace
end NHBandPoisson
