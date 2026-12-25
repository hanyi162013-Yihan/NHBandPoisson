module

public import NHBandPoisson.PoissonMatchingVagueConvergence

/-! Matching a finite target configuration with vanishing displacement
implies vague convergence and exact eventual equality of total counts. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported

namespace NHBandPoisson.FinitePlanarPoisson

open PlanarVagueMeasure

theorem MatchesWithin.count_eq {p q : State} {r : ℝ} (h : MatchesWithin r p q) :
    p.1=q.1 := by
  obtain ⟨e,_⟩ := h
  simpa using Fintype.card_congr e

theorem tendsto_configuration_of_matchesWithin {p : ℕ → State} {q : State}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ n in atTop,MatchesWithin (r n) (p n) q) :
    Tendsto (fun n ↦ configuration (p n)) atTop (𝓝 (configuration q)) := by
  apply PlanarVagueMeasure.tendsto_iff_testIntegral.mpr
  intro f
  let N := (configuration q).measure.real univ
  have hN : 0≤N := measureReal_nonneg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(N+1)
  have hη : 0<η := by unfold η; positivity
  have hBound : η*N<ε := by
    have he : η*(N+1)=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hη,he]
  have hF := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  obtain ⟨d,hd,hNear⟩ := Metric.uniformContinuous_iff.mp hF η hη
  filter_upwards [h,hr.eventually (gt_mem_nhds hd)] with n hn hSmall
  have hErr := abs_testIntegral_sub_le_of_pointMatching hn f MeasurableSet.univ
    (fun a b hab _ ↦ by
      have he := hNear (show dist a b<d from (dist_eq_norm a b).symm ▸ hab.trans_lt hSmall)
      simpa only [Real.dist_eq] using he.le)
    (fun a _ _ ha ↦ (ha (mem_univ a)).elim)
  rw [Real.dist_eq]
  exact hErr.trans_lt hBound

end NHBandPoisson.FinitePlanarPoisson
