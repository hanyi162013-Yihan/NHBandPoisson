module

public import ExpandedBorelLaplaceError

/-! Stability of the full Laplace limit when a bounded observation
window is tested by a Borel function of arbitrary nonnegative height. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson
namespace ExpandedBorelLaplace

theorem tendsto_of_counts {Ω J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, Fintype (J n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Y : ∀ n, Ω n → J n → ℂ) (hY : ∀ n, Measurable (Y n))
    (hCount : ∀ R > 0, ∀ᶠ n in atTop, ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      |(∫ ω, ∑ j, U.indicator (1:ℂ → ℝ) (Y n ω j) ∂μ n) - volume.real U| ≤ 1 * volume.real U)
    (hContinuous : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      Tendsto (fun n ↦ ∫ ω, Real.exp (-(∑ j, g (Y n ω j))) ∂μ n)
        atTop (𝓝 (unitPlanarPoissonLaplace g)))
    {f : ℂ → ℝ} (hf : Measurable f) (hfc : HasCompactSupport f)
    (hf₀ : ∀ x, 0 ≤ f x) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (-(∑ j, f (Y n ω j))) ∂μ n)
      atTop (𝓝 (unitPlanarPoissonLaplace f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hgc,hg₀,hg'⟩ := exists_approximation hf hfc hf₀ (show 0 < ε/4 by positivity)
  obtain ⟨R,hR,hK⟩ := (discrepancy_compact hfc hgc).isBounded.subset_ball_lt 0 (0:ℂ)
  have hL := (unit_error hf hg.measurable hfc hgc hf₀ hg₀).trans hg'
  filter_upwards [hCount R hR,Metric.tendsto_nhds.mp (hContinuous g hg hgc hg₀)
    (ε/4) (by positivity)] with n hn ht
  have hb := integral_error (μ n) (hY n) hf hg.measurable hfc hgc hf₀ hg₀
    (hK.trans ball_subset_closedBall) hn
  rw [dist_comm] at hL
  refine (dist_triangle _ (∫ ω, Real.exp (-(∑ j, g (Y n ω j))) ∂μ n) _).trans_lt ?_
  refine (add_le_add hb (dist_triangle _ (unitPlanarPoissonLaplace g) _)).trans_lt ?_
  linarith only [ht,hL,hg']

/-- The partition may stay fixed as the center ranges over the bulk. -/
theorem uniform_of_moving {δ a : ℝ} (hδ' : δ < 1) {F : ℕ → ℂ → ℝ}
    (h : ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → Tendsto (fun n ↦ F n (z n)) atTop (𝓝 a)) :
    TendstoUniformlyOn F (fun _ ↦ a) atTop (bulk δ) := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he (n : ℕ) : ∃ z ∈ bulk δ, (∃ w ∈ bulk δ, ε ≤ dist a (F n w)) →
      ε ≤ dist a (F n z) := by
    by_cases hn : ∃ w ∈ bulk δ, ε ≤ dist a (F n w)
    · exact ⟨hn.choose,hn.choose_spec.1,fun _ ↦ hn.choose_spec.2⟩
    · exact ⟨0,by simp [bulk,hδ'.le],fun hw ↦ (hn hw).elim⟩
  choose z hz hz' using he
  filter_upwards [Metric.tendsto_nhds.mp (h z hz) ε hε] with n hn w hw
  rw [dist_comm] at hn
  exact lt_of_not_ge (fun hbad ↦ hn.not_ge (hz' n ⟨w,hw,hbad⟩))

end ExpandedBorelLaplace
end NHBandPoisson
