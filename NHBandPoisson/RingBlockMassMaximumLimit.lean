module

public import NHBandPoisson.CriticalRingBlockEquidistribution
public import NHBandPoisson.RingCenteredBridgeMaximumAtomless
public import NHBandPoisson.RingEigenlineLengthEnergySublinearWidth
public import NHBandPoisson.UniformRealDistributionConvergence

/-! The exact finite block maximum converges to the sup norm of the
centered Brownian bridge, with uniform convergence of its distribution. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def ringBlockMassMaximumDeviation (k : ℕ) (y : RingIncrements (k + 1)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin (k + 1) ↦
    |((k + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j - 1|

theorem ringBlockMassMaximumDeviation_le_iff (k : ℕ) (y : RingIncrements (k + 1)) (a : ℝ) :
    ringBlockMassMaximumDeviation k y ≤ a ↔
      ∀ j, |((k + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j - 1| ≤ a := by
  simp only [ringBlockMassMaximumDeviation, Finset.sup'_le_iff, Finset.mem_univ, true_implies]

theorem norm_ringScaledBlockMassReadout_sub_one_eq (k : ℕ) {W : ℝ} (hW : 0 < W)
    (y : RingIncrements (k + 1)) :
    ‖ringScaledBlockMassReadout (k + 1) W y - 1‖ = ringBlockMassMaximumDeviation k y := by
  have hIff (a : ℝ) (ha : 0 ≤ a) :
      ‖ringScaledBlockMassReadout (k + 1) W y - 1‖ ≤ a ↔ ringBlockMassMaximumDeviation k y ≤ a := by
    rw [ringBlockMassMaximumDeviation_le_iff]
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      ringScaledBlockMassReadout_mem_closedBall_one_iff k hW ha y
  have hNonneg : 0 ≤ ringBlockMassMaximumDeviation k y :=
    Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin (k + 1))) (abs_nonneg _)
  exact le_antisymm ((hIff _ hNonneg).mpr le_rfl) ((hIff _ (norm_nonneg _)).mp le_rfl)

theorem norm_ringBlockMassFluctuationReadout_eq (k : ℕ) {W : ℝ} (hW : 0 < W)
    (y : RingIncrements (k + 1)) :
    let s := Real.sqrt (((k + 1 : ℕ) : ℝ) / W)
    let c := Real.sqrt (W / ((k + 1 : ℕ) : ℝ))
    ‖ringBlockMassFluctuationReadout (k + 1) s (ringIncrementPathReadout (k + 1) c y)‖ =
      ringBlockMassMaximumDeviation k y / s := by
  intro s c
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  change ‖s⁻¹ • (ringScaledBlockMassReadout (k + 1) W y - 1)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs),
    norm_ringScaledBlockMassReadout_sub_one_eq k hW, div_eq_mul_inv, mul_comm]

theorem continuous_scaledRingBlockMassMaximumDeviation (k : ℕ) {W : ℝ} (hW : 0 < W) :
    Continuous (fun y ↦ ringBlockMassMaximumDeviation k y / Real.sqrt (((k + 1 : ℕ) : ℝ) / W)) := by
  simp_rw [← norm_ringBlockMassFluctuationReadout_eq k hW]
  exact (((continuous_ringBlockMassFluctuationReadout (Nat.succ_pos k) _).comp
    (continuous_ringIncrementPathReadout _ _))).norm

def quadraticRingCenteredBridgeNormLaw (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    ProbabilityMeasure ℝ :=
  (quadraticRingCenteredBridgeLaw q hq hq').map norm

theorem quadraticRingCenteredBridgeNormLaw_singleton {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ) :
    (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ) {a} = 0 :=
  measure_quadraticRingCenteredBridgeNorm_singleton hq hq' a

def ringBlockEquidistributionProbability {k : ℕ}
    (μ : ProbabilityMeasure (RingIncrements (k + 1))) (ε : ℝ) : ℝ :=
  (μ : Measure (RingIncrements (k + 1))).real {y | ∀ j, |((k + 1 : ℕ) : ℝ) *
    normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j - 1| ≤ ε}

theorem cdf_map_scaledRingBlockMassMaximumDeviation (k : ℕ) {W : ℝ} (hW : 0 < W)
    (μ : ProbabilityMeasure (RingIncrements (k + 1))) (a : ℝ) :
    let s := Real.sqrt (((k + 1 : ℕ) : ℝ) / W)
    cdf (μ.map (fun y ↦ ringBlockMassMaximumDeviation k y / s) : Measure ℝ) a =
      ringBlockEquidistributionProbability μ (a * s) := by
  intro s
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (by positivity) hW)
  rw [ringBlockEquidistributionProbability, cdf_eq_real, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (continuous_scaledRingBlockMassMaximumDeviation k hW).measurable measurableSet_Iic]
  congr 1
  ext y
  change ringBlockMassMaximumDeviation k y / s ≤ a ↔ _
  rw [div_le_iff₀ hs, ringBlockMassMaximumDeviation_le_iff]
  rfl

theorem tendsto_rightEigenline_blockMassMaximumLaw_of_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ ringBlockMassMaximumDeviation (k n) y /
        Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)))) atTop
      (𝓝 (quadraticRingCenteredBridgeNormLaw 0 le_rfl zero_lt_one)) := by
  have h := tendsto_lengthEnergyBlockMassFluctuationLaw_of_sublinearWidth m k z hk hK
    hz hWidth hScale hEnergy
  refine ((ProbabilityMeasure.continuous_map continuous_norm).continuousAt.tendsto.comp h).congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_norm.measurable
    (((continuous_ringBlockMassFluctuationReadout (Nat.succ_pos (k n)) _).comp
      (continuous_ringIncrementPathReadout _ _))).measurable]
  congr 1
  funext y
  exact norm_ringBlockMassFluctuationReadout_eq (k n) (by positivity) y

theorem tendsto_leftEigenline_blockMassMaximumLaw_of_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ ringBlockMassMaximumDeviation (k n) y /
        Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)))) atTop
      (𝓝 (quadraticRingCenteredBridgeNormLaw 0 le_rfl zero_lt_one)) := by
  have hNorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    tendsto_rightEigenline_blockMassMaximumLaw_of_sublinearWidth m k (fun n ↦ Complex.conjCLE (z n))
      hk hK (fun n ↦ by rw [hNorm]; exact hz n) hWidth hScale (by simpa only [hNorm] using hEnergy)

theorem tendstoUniformly_blockEquidistributionProbability_of_blockMassMaximumLaw
    (m k : ℕ → ℕ) (P : ∀ n, ProbabilityMeasure (RingIncrements (k n + 1)))
    (hP : Tendsto (fun n ↦ (P n).map (fun y ↦ ringBlockMassMaximumDeviation (k n) y /
      Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)))) atTop
        (𝓝 (quadraticRingCenteredBridgeNormLaw 0 le_rfl zero_lt_one))) :
    TendstoUniformly (fun n a ↦ ringBlockEquidistributionProbability (P n)
      (a * Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ))))
      (cdf (quadraticRingCenteredBridgeNormLaw 0 le_rfl zero_lt_one : Measure ℝ)) atTop := by
  have h := tendstoUniformly_cdf_of_tendsto_of_singletons_null hP
    (quadraticRingCenteredBridgeNormLaw_singleton le_rfl zero_lt_one)
  have he (n : ℕ) (a : ℝ) := cdf_map_scaledRingBlockMassMaximumDeviation
    (k n) (by positivity : 0 < ((m n + 2 : ℕ) : ℝ)) (P n) a
  simpa only [he] using h

end NHBandPoisson

