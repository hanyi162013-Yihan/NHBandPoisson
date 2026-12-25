module

public import NHBandPoisson.CriticalRingMassUpperTails
public import NHBandPoisson.LogGaussianTailMoments

/-! Critical mass-profile limit laws have all positive power moments
of the mass maximum and participation, and exponential moments of entropy. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem integrable_massProfile_moments_of_normalizedBridge_comparison
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
      (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real U))
    (p : ℕ) :
    Integrable (fun f ↦ ‖f‖ ^ p) (R : Measure C(unitInterval, ℝ)) ∧
      Integrable (fun f ↦ (unitIntervalMassStatistics f).1 ^ p) (R : Measure C(unitInterval, ℝ)) ∧
      Integrable (fun f ↦ Real.exp ((p : ℝ) * (unitIntervalMassStatistics f).2))
        (R : Measure C(unitInterval, ℝ)) := by
  let X := C(unitInterval, ℝ)
  let μ := (R : Measure X)
  let M (f : X) := (unitIntervalMassStatistics f).1
  let H (f : X) := Real.exp ((unitIntervalMassStatistics f).2)
  obtain ⟨K, hK, hTail⟩ := exists_eventually_massProfile_upperTails_of_normalizedBridge_comparison
    ha hC R hComp (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hD : 0 < 2 / (2 * a ^ 2) := by positivity
  have hM (f : X) : 0 ≤ M f := by
    have h := unitIntervalPathMean_mono (f := (0 : X)) (g := f ^ 2) (fun t ↦ by
      change 0 ≤ (f t) ^ 2
      exact sq_nonneg _)
    rw [map_zero] at h
    exact h
  have hPart : ∀ᶠ x : ℝ in atTop, μ.real {f | Real.exp x < M f} ≤
      K * Real.exp (-(2 / (2 * a ^ 2)) * x ^ 2) :=
    hTail.mono fun _ hn ↦ (measureReal_mono (fun _ hf ↦ Or.inl hf)).trans hn.2
  have hEntropy : ∀ᶠ x : ℝ in atTop, μ.real {f | Real.exp x < H f} ≤
      K * Real.exp (-(2 / (2 * a ^ 2)) * x ^ 2) :=
    hTail.mono fun _ hn ↦ (measureReal_mono
      (fun _ hf ↦ Or.inr (Real.exp_lt_exp.mp hf))).trans hn.2
  have hI : Integrable (fun f ↦ H f ^ p) μ := integrable_pow_of_logGaussian_tail μ
    (Real.continuous_exp.comp continuous_unitIntervalMassStatistics.snd).measurable.aemeasurable
    (fun f ↦ Real.exp_nonneg _) hK.le hD hEntropy p
  refine ⟨integrable_pow_of_logGaussian_tail μ continuous_norm.measurable.aemeasurable norm_nonneg
    hK.le hD (hTail.mono fun _ hn ↦ hn.1) p,
    integrable_pow_of_logGaussian_tail μ continuous_unitIntervalMassStatistics.fst.measurable.aemeasurable
      hM hK.le hD hPart p, ?_⟩
  simpa only [H, ← Real.exp_nat_mul] using hI

theorem exists_event_comparison_and_moments_of_criticalMassProfile_weakLimit
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hR :
      let F (n : ℕ) := ringScaledBlockMassReadout (k n + 1) ((m n + 2 : ℕ) : ℝ)
      Tendsto ((fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map (F n)) ∘ ψ)
        atTop (𝓝 R) ∨
      Tendsto ((fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map (F n)) ∘ ψ)
        atTop (𝓝 R)) :
    ∃ C > (0 : ℝ), (∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
      (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath (Real.sqrt ratio)) : Measure C(unitInterval, ℝ)).real U)) ∧
      ∀ p : ℕ,
        Integrable (fun f ↦ ‖f‖ ^ p) (R : Measure C(unitInterval, ℝ)) ∧
        Integrable (fun f ↦ (unitIntervalMassStatistics f).1 ^ p) (R : Measure C(unitInterval, ℝ)) ∧
        Integrable (fun f ↦ Real.exp ((p : ℝ) * (unitIntervalMassStatistics f).2))
          (R : Measure C(unitInterval, ℝ)) := by
  let X := C(unitInterval, ℝ)
  let Q := ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
    (unitIntervalNormalizedExponentialPath (Real.sqrt ratio)) : Measure X)
  have hCompare : ∃ C > (0 : ℝ), ∀ U : Set X, MeasurableSet U →
      (R : Measure X).real U ≤ C * Real.sqrt (Q.real U) := by
    rcases hR with hR | hR
    · obtain ⟨C, hC, hFurther⟩ := exists_comparison_rightEigenlineScaledBlockMassPath_subsequences
        m k z hk hK hz hWidth hRatioPos.le hB hRatio hEnergy
      obtain ⟨φ, hφ, S, hS, _, _, hBounds⟩ := hFurther ψ hψ
      have he : S = R := tendsto_nhds_unique hS (hR.comp hφ.tendsto_atTop)
      subst S
      exact ⟨C, hC, fun U hU ↦ (hBounds U hU).1⟩
    · obtain ⟨C, hC, hFurther⟩ := exists_comparison_leftEigenlineScaledBlockMassPath_subsequences
        m k z hk hK hz hWidth hRatioPos.le hB hRatio hEnergy
      obtain ⟨φ, hφ, S, hS, _, _, hBounds⟩ := hFurther ψ hψ
      have he : S = R := tendsto_nhds_unique hS (hR.comp hφ.tendsto_atTop)
      subst S
      exact ⟨C, hC, fun U hU ↦ (hBounds U hU).1⟩
  obtain ⟨C, hC, hCompare⟩ := hCompare
  exact ⟨C, hC, hCompare,
    integrable_massProfile_moments_of_normalizedBridge_comparison (Real.sqrt_pos.mpr hRatioPos) hC R hCompare⟩

end NHBandPoisson

