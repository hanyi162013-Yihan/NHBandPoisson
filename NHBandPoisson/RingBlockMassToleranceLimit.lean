module

public import NHBandPoisson.RingBlockMassMaximumLimit

/-! The uniform maximum law also determines all moving tolerance
probabilities at the subcritical fluctuation scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem cdf_quadraticRingCenteredBridgeNormLaw_zero {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    cdf (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ) 0 = 0 := by
  let μ := (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ)
  have he : norm ⁻¹' (Iic (0 : ℝ)) = (norm : C(unitInterval, ℝ) → ℝ) ⁻¹' {0} := by
    ext f
    change ‖f‖ ≤ 0 ↔ ‖f‖ = 0
    exact ⟨fun h ↦ le_antisymm h (norm_nonneg _), le_of_eq⟩
  change cdf μ 0 = 0
  rw [cdf_eq_real, measureReal_def]
  change ((quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).map norm (Iic 0)).toReal = 0
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic, he,
    ← Measure.map_apply continuous_norm.measurable (measurableSet_singleton (0 : ℝ)),
    measure_quadraticRingCenteredBridgeNorm_singleton hq hq' 0, ENNReal.toReal_zero]

theorem tendsto_ringBlockEquidistributionProbability_of_normalizedTolerance
    {k : ℕ → ℕ} (P : ∀ n, ProbabilityMeasure (RingIncrements (k n + 1)))
    {s ε : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {F : ℝ → ℝ} {p : ℝ}
    (h : TendstoUniformly (fun n a ↦ ringBlockEquidistributionProbability (P n) (a * s n)) F atTop)
    (hF : Tendsto (fun n ↦ F (ε n / s n)) atTop (𝓝 p)) :
    Tendsto (fun n ↦ ringBlockEquidistributionProbability (P n) (ε n)) atTop (𝓝 p) := by
  apply hF.congr_dist
  apply tendsto_order.mpr
  refine ⟨fun δ hδ ↦ Eventually.of_forall fun _ ↦ hδ.trans_le dist_nonneg, ?_⟩
  intro δ hδ
  filter_upwards [Metric.tendstoUniformly_iff.mp h δ hδ] with n hn
  simpa only [div_mul_cancel₀ _ (hs n).ne'] using hn (ε n / s n)

theorem tendsto_ringBlockEquidistributionProbability_of_scaledTolerance_limit
    {k : ℕ → ℕ} (P : ∀ n, ProbabilityMeasure (RingIncrements (k n + 1)))
    {s ε : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : TendstoUniformly (fun n a ↦ ringBlockEquidistributionProbability (P n) (a * s n))
      (cdf (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ)) atTop)
    {a : ℝ} (hε : Tendsto (fun n ↦ ε n / s n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ringBlockEquidistributionProbability (P n) (ε n)) atTop
      (𝓝 (cdf (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ) a)) :=
  tendsto_ringBlockEquidistributionProbability_of_normalizedTolerance P hs h
    ((continuous_cdf_of_singletons_null _ (quadraticRingCenteredBridgeNormLaw_singleton hq hq')).continuousAt.tendsto.comp hε)

theorem tendsto_ringBlockEquidistributionProbability_one_of_scaledTolerance_atTop
    {k : ℕ → ℕ} (P : ∀ n, ProbabilityMeasure (RingIncrements (k n + 1)))
    {s ε : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : TendstoUniformly (fun n a ↦ ringBlockEquidistributionProbability (P n) (a * s n))
      (cdf (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ)) atTop)
    (hε : Tendsto (fun n ↦ ε n / s n) atTop atTop) :
    Tendsto (fun n ↦ ringBlockEquidistributionProbability (P n) (ε n)) atTop (𝓝 1) :=
  tendsto_ringBlockEquidistributionProbability_of_normalizedTolerance P hs h
    ((tendsto_cdf_atTop _).comp hε)

theorem tendstoUniformly_right_left_blockEquidistributionProbability_of_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    let s (n : ℕ) := Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ))
    let F := cdf (quadraticRingCenteredBridgeNormLaw 0 le_rfl zero_lt_one : Measure ℝ)
    TendstoUniformly (fun n a ↦ ringBlockEquidistributionProbability
      (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)) (a * s n)) F atTop ∧
    TendstoUniformly (fun n a ↦ ringBlockEquidistributionProbability
      (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)) (a * s n)) F atTop :=
  ⟨tendstoUniformly_blockEquidistributionProbability_of_blockMassMaximumLaw m k _
    (tendsto_rightEigenline_blockMassMaximumLaw_of_sublinearWidth m k z hk hK hz hWidth hScale hEnergy),
    tendstoUniformly_blockEquidistributionProbability_of_blockMassMaximumLaw m k _
      (tendsto_leftEigenline_blockMassMaximumLaw_of_sublinearWidth m k z hk hK hz hWidth hScale hEnergy)⟩

end NHBandPoisson

