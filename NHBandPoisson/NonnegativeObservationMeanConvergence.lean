module

public import NHBandPoisson.NonnegativeTailMomentConvergence
public import NHBandPoisson.IndependentEmpiricalWeakLimit
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A uniform inverse-square tail bound gives convergence of means
under weak convergence, allowing countably many atoms in the limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem tendsto_integral_of_tendsto_nonnegative_observationLaw_of_invSquare
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hY₀ : ∀ n, 0 ≤ᵐ[μ] Y n)
    {K : ℝ} (hBound : ∀ n t, 0 < t → μ.real {p | t < Y n p} ≤ K/t^2)
    {Q : ProbabilityMeasure ℝ} (hQ₀ : ∀ᵐ x ∂(Q:Measure ℝ), 0 ≤ x) (hQ : Integrable id (Q:Measure ℝ))
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hY n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ∫ p, Y n p ∂μ) atTop (𝓝 (∫ x, x ∂(Q:Measure ℝ))) := by
  let g := inverseSquareTailMajorant K
  have hg : IntegrableOn g (Ioi 0) := integrableOn_inverseSquareTailMajorant K
  have hB (n : ℕ) (t : ℝ) (ht : 0 < t) : μ.real {p | t < Y n p} ≤ g t := by
    by_cases h : t ≤ 1
    · simpa only [g,inverseSquareTailMajorant,if_pos h] using
        (measureReal_le_one : μ.real {p | t < Y n p} ≤ 1)
    · simpa only [g,inverseSquareTailMajorant,if_neg h] using hBound n t ht
  have hI n := integrable_of_nonnegative_tail_le μ (hY n).aemeasurable (hY₀ n) hg (hB n)
  have hAtoms : Set.Countable {t : ℝ | 0 < (Q:Measure ℝ) {t}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (μ:=(Q:Measure ℝ)) measurableSet_singleton
      (fun _ _ h ↦ disjoint_singleton.mpr h)
  have hAE : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), (Q:Measure ℝ) {t} = 0 := by
    apply ae_iff.mpr
    simpa only [pos_iff_ne_zero] using hAtoms.measure_zero (volume.restrict (Ioi (0:ℝ)))
  have hTail : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n ↦ μ.real {p | t < Y n p}) atTop (𝓝 ((Q:Measure ℝ).real (Ioi t))) := by
    filter_upwards [hAE] with t ht
    have hNull : (Q:Measure ℝ) (frontier (Ioi t)) = 0 := by rwa [frontier_Ioi]
    have h := (ENNReal.tendsto_toReal (measure_ne_top (Q:Measure ℝ) (Ioi t))).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hLaw hNull)
    refine h.congr fun n ↦ ?_
    exact congrArg ENNReal.toReal (Measure.map_apply (hY n) measurableSet_Ioi)
  have hEq := hQ.integral_eq_integral_meas_lt hQ₀
  simp only [id_eq] at hEq
  simp_rw [(hI _).integral_eq_integral_meas_lt (hY₀ _),hEq]
  apply tendsto_integral_of_dominated_convergence g ?_ hg ?_ hTail
  · intro n
    have hm : Antitone (fun t : ℝ ↦ μ {p | t < Y n p}) :=
      fun _ _ h ↦ measure_mono (fun _ ht ↦ h.trans_lt ht)
    exact hm.measurable.ennreal_toReal.aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hB n t ht

end NHBandPoisson
