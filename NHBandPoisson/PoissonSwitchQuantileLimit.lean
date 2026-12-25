module

public import NHBandPoisson.PoissonSwitchEmpiricalCDF
public import NHBandPoisson.QuantileObservationLimit

/-! Finite collections of count-normalized Poisson switch quantiles
converge to the corresponding evaluations of the scaled bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_sqrt_count_atTop_of_tendsto_rate {r : ℕ → ℕ} {N : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hr : Tendsto r atTop atTop) (hRate : Tendsto (fun n ↦ N n/(r n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ Real.sqrt (N n)) atTop atTop := by
  have hCast : Tendsto (fun n ↦ (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hMul := hCast.atTop_mul_pos hc hRate
  apply Real.tendsto_sqrt_atTop.comp
  apply hMul.congr'
  filter_upwards [hr.eventually_ge_atTop 1] with n hn
  have hn₀ : 0 < (r n:ℝ) := by exact_mod_cast hn
  change (r n:ℝ)*(N n/(r n:ℝ)) = N n
  field_simp [hn₀.ne']

namespace PlanarPoissonSample

theorem poissonCountNormalizedSwitchBridgePath_zero_one (n : ℕ) (p : State) :
    poissonCountNormalizedSwitchBridgePath n p 0 = 0 ∧
      poissonCountNormalizedSwitchBridgePath n p 1 = 0 := by
  simp [poissonCountNormalizedSwitchBridgePath,poissonInterpolatedCenteredSwitchPath_zero]

theorem ae_tendsto_sqrt_poissonLineSwitchCountReal_nat :
    ∀ᵐ p ∂law, Tendsto (fun n : ℕ ↦ Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)) atTop atTop :=
  ae_tendsto_poissonLineSwitchRate_nat.mono fun _ h ↦
    tendsto_sqrt_count_atTop_of_tendsto_rate (by positivity) tendsto_id h

theorem ae_eventually_uniform_poissonCountNormalizedRawSwitchBridgeProfile_sub_lt :
    ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ u : unitInterval,
      |poissonCountNormalizedRawSwitchBridgeProfile n p u-poissonCountNormalizedSwitchBridgePath n p u| < ε := by
  let a := (4/Real.pi)/2
  let s := Real.sqrt a
  have ha : 0 < a := by unfold a; positivity
  have hs : 0 < s := Real.sqrt_pos_of_pos ha
  filter_upwards [ae_tendsto_poissonLineSwitchRate_nat,ae_eventually_uniform_poissonRawSwitchBridgeProfile_sub_lt]
    with p hR hA
  have hC : Tendsto (fun n ↦ poissonSwitchCountRealRate n p) atTop (𝓝 (4/Real.pi)) := hR
  have hLarge : ∀ᶠ n in atTop, a < poissonSwitchCountRealRate n p :=
    hC.eventually (lt_mem_nhds (half_lt_self (by positivity)))
  intro ε hε
  filter_upwards [hLarge,hA (ε*s/2) (by positivity)] with n hn he u
  let c := (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hC' : c ≤ s⁻¹ := by
    simpa only [c,one_div] using one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt hn.le)
  change |c*poissonRawSwitchBridgeProfile n p u-c*unitIntervalBridge (poissonInterpolatedCenteredSwitchPath n p) u| < ε
  rw [← mul_sub,abs_mul,abs_of_nonneg hc]
  calc
    _ ≤ s⁻¹*(ε*s/2) := mul_le_mul hC' (he u).le (abs_nonneg _) (inv_nonneg.mpr hs.le)
    _ = ε/2 := by field_simp [hs.ne']
    _ < ε := half_lt_self hε

theorem ae_eventually_uniform_poissonSwitchEmpiricalCDF_sub_path_lt :
    ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ u : unitInterval,
      |Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)*((poissonSwitchEmpiricalCDF n p u:ℝ)-(u:ℝ))-
        poissonCountNormalizedSwitchBridgePath n p u| < ε :=
  ae_eventually_uniform_poissonCountNormalizedRawSwitchBridgeProfile_sub_lt.mono fun _ hp ε hε ↦
    (hp ε hε).mono fun _ hn u ↦ by
      rw [poissonSwitchEmpiricalCDF_discrepancy_eq]
      exact hn u

theorem tendsto_poissonCountNormalizedSwitchBridgeReplicatedPathLaw (J : Type*) [Fintype J] :
    Tendsto (fun n ↦ observationLaw law (Measurable.of_eval (fun _ : J ↦
      measurable_poissonCountNormalizedSwitchBridgePath n))) atTop
      (𝓝 (poissonCountNormalizedSwitchBridgePathLimitLaw.map (fun f (_ : J) ↦ f))) := by
  let d (f : C(unitInterval, ℝ)) (_ : J) := f
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  refine ((ProbabilityMeasure.continuous_map hd).continuousAt.tendsto.comp
    tendsto_poissonCountNormalizedSwitchBridgePathLaw).congr
    fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (law.map (poissonCountNormalizedSwitchBridgePath n)).map d =
    law.map (d ∘ poissonCountNormalizedSwitchBridgePath n)
  rw [Measure.map_map hd.measurable (measurable_poissonCountNormalizedSwitchBridgePath n)]

theorem poissonCountNormalizedSwitchBridgePathLimitLaw_map_neg :
    poissonCountNormalizedSwitchBridgePathLimitLaw.map (fun f : C(unitInterval, ℝ) ↦ -f) =
      poissonCountNormalizedSwitchBridgePathLimitLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let K (f : C(unitInterval, ℝ)) := c • f
  let N (f : C(unitInterval, ℝ)) := -f
  have hK : Measurable K := (continuous_id.const_smul c).measurable
  have hN : Measurable N := continuous_neg.measurable
  have hSym : μ.map N = μ :=
    congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianBridgePathLaw_map_neg
  have he : N ∘ K = K ∘ N := by funext f; exact (smul_neg c f).symm
  change (μ.map K).map N = μ.map K
  rw [Measure.map_map hN hK,he,← Measure.map_map hK hN,hSym]

theorem measurable_poissonCountNormalizedSwitchQuantileEval {I : Type*} (t : I → unitInterval) (n : ℕ) :
    Measurable (fun p i ↦ poissonCountNormalizedSwitchQuantileDiscrepancy n p (t i)) :=
  Measurable.of_eval fun i ↦ measurable_poissonCountNormalizedSwitchQuantileDiscrepancy n (t i)

set_option maxHeartbeats 8000000 in
theorem tendsto_poissonCountNormalizedSwitchQuantileEvalLaw {I : Type*} [Fintype I] (t : I → unitInterval) :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonCountNormalizedSwitchQuantileEval t n)) atTop
      (𝓝 (poissonCountNormalizedSwitchBridgePathLimitLaw.map (fun f i ↦ f (t i)))) := by
  let d (f : C(unitInterval, ℝ)) (_ : Unit) := f
  let G (n : ℕ) (p : State) := d (poissonCountNormalizedSwitchBridgePath n p)
  let F (n : ℕ) (p : State) (_ : I) := poissonSwitchEmpiricalCDF n p
  let r (n : ℕ) (p : State) (_ : I) := Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)
  let v (_ : I) := ()
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hG (n : ℕ) : Measurable (G n) := hd.measurable.comp (measurable_poissonCountNormalizedSwitchBridgePath n)
  have hL : Tendsto (fun n ↦ observationLaw law (hG n)) atTop
      (𝓝 (poissonCountNormalizedSwitchBridgePathLimitLaw.map d)) :=
    tendsto_poissonCountNormalizedSwitchBridgeReplicatedPathLaw Unit
  have hA : ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i u,
      |r n p i*((F n p i u:ℝ)-(u:ℝ))-G n p (v i) u| < ε :=
    ae_eventually_uniform_poissonSwitchEmpiricalCDF_sub_path_lt.mono fun _ hp ε hε ↦
      (hp ε hε).mono fun _ hn _ u ↦ hn u
  have h := tendsto_quantileObservationLaw_of_tight_path_approximation law t v F
    (fun n p _ ↦ monotone_poissonSwitchEmpiricalCDF n p) r G hG
    (fun n p _ ↦ poissonCountNormalizedSwitchBridgePath_zero_one n p)
    (ae_tendsto_sqrt_poissonLineSwitchCountReal_nat.mono fun _ hp _ ↦ hp) hA
    (measurable_poissonCountNormalizedSwitchQuantileEval t) hL
  have hEq : ((poissonCountNormalizedSwitchBridgePathLimitLaw.map d).map (fun f i ↦ -f (v i) (t i))) =
      poissonCountNormalizedSwitchBridgePathLimitLaw.map (fun f i ↦ f (t i)) := by
    apply ProbabilityMeasure.toMeasure_injective
    let Q := (poissonCountNormalizedSwitchBridgePathLimitLaw : Measure C(unitInterval, ℝ))
    let T (f : Unit → C(unitInterval, ℝ)) (i : I) := -f (v i) (t i)
    let N (f : C(unitInterval, ℝ)) := -f
    let E (f : C(unitInterval, ℝ)) (i : I) := f (t i)
    have hT : Measurable T := measurable_pi_iff.mpr fun i ↦
      ((ContinuousMap.measurable_eval (t i)).comp (measurable_pi_apply (v i))).neg
    have hN : Measurable N := continuous_neg.measurable
    have hE : Measurable E := measurable_pi_iff.mpr fun i ↦ ContinuousMap.measurable_eval (t i)
    have hS : Q.map N = Q := congrArg ProbabilityMeasure.toMeasure
      poissonCountNormalizedSwitchBridgePathLimitLaw_map_neg
    have he : T ∘ d = E ∘ N := by funext f i; rfl
    change (Q.map d).map T = Q.map E
    rw [Measure.map_map hT hd.measurable,he,← Measure.map_map hE hN,hS]
  rw [hEq] at h
  exact h

end PlanarPoissonSample

end NHBandPoisson
