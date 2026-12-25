module

public import NHBandPoisson.NonnegativeObservationMeanConvergence

/-! An eventual integrable tail majorant controls the means of
a varying family of nonnegative probability laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_id_of_tendsto_nonnegative_tails_of_eventually_le
    (P : ℕ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (hP₀ : ∀ n, ∀ᵐ x ∂(P n:Measure ℝ), 0 ≤ x)
    (hQ₀ : ∀ᵐ x ∂(Q:Measure ℝ), 0 ≤ x) (hQ : Integrable id (Q:Measure ℝ))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hBound : ∀ᶠ n in atTop, ∀ t > 0, (P n:Measure ℝ).real (Ioi t) ≤ g t)
    (hTail : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n ↦ (P n:Measure ℝ).real (Ioi t)) atTop (𝓝 ((Q:Measure ℝ).real (Ioi t)))) :
    Tendsto (fun n ↦ ∫ x, x ∂(P n:Measure ℝ)) atTop (𝓝 (∫ x, x ∂(Q:Measure ℝ))) := by
  have hEqQ := hQ.integral_eq_integral_meas_lt hQ₀
  change (∫ x, x ∂(Q:Measure ℝ)) = ∫ t in Ioi 0, (Q:Measure ℝ).real (Ioi t) at hEqQ
  have hI : ∀ᶠ n in atTop, Integrable id (P n:Measure ℝ) := hBound.mono fun n hn ↦
    integrable_of_nonnegative_tail_le (P n:Measure ℝ) measurable_id.aemeasurable (hP₀ n) hg hn
  have hEq : ∀ᶠ n in atTop, (∫ x, x ∂(P n:Measure ℝ)) =
      ∫ t in Ioi 0, (P n:Measure ℝ).real (Ioi t) := hI.mono fun n hn ↦
    hn.integral_eq_integral_meas_lt (hP₀ n)
  rw [hEqQ]
  refine (tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg hTail).congr' (hEq.mono fun _ hn ↦ hn.symm)
  · apply Eventually.of_forall
    intro n
    have hm : Antitone (fun t : ℝ ↦ (P n:Measure ℝ) (Ioi t)) :=
      fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)
    exact hm.measurable.ennreal_toReal.aestronglyMeasurable
  · filter_upwards [hBound] with n hn
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hn t ht

end NHBandPoisson
