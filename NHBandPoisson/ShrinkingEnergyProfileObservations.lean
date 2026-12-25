module

public import NHBandPoisson.ShrinkingEnergyEigenlineBridge
public import NHBandPoisson.OriginProfileObservations

/-! Range and normalized mass observations of the conditional bridge in
the wider shrinking spectral window. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_shrinkingEnergyScale_of_separate_rates (ℓ : ℕ → ℕ) (W : ℕ → ℝ)
    (hW : ∀ n, 0 < W n) (z : ℕ → ℂ)
    (hLog : Tendsto (fun n ↦ (ℓ n : ℝ) * (Real.log (W n)) ^ 2 / W n) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ (ℓ n : ℝ) * W n * ‖z n‖ ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (ℓ n : ℝ) * (W n * ‖z n‖ ^ 2 + Real.log (W n)) ^ 2 / W n) atTop (𝓝 0) := by
  have h := (hEnergy.add hLog).const_mul (2 : ℝ)
  rw [add_zero, mul_zero] at h
  refine squeeze_zero (fun n ↦ by positivity [hW n]) (fun n ↦ ?_) h
  let a := W n * ‖z n‖ ^ 2
  let b := Real.log (W n)
  have hb : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith only [sq_nonneg (a - b)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (hW n).le).trans_eq ?_
  unfold a b
  field_simp [(hW n).ne']

section

variable (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
variable (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
variable (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
  (((m n + 2 : ℕ) : ℝ) * ‖z n‖ ^ 2 + Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 /
    ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))

include hK hz hWidth hScale

theorem tendsto_shrinkingEnergyLogMassRangeLaw :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y))
      atTop (𝓝 (quadraticRingBridgeRangeLaw 0 le_rfl zero_lt_one)) :=
  tendsto_ringLogMassRangeLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n)) (fun _ ↦ Real.sqrt_nonneg _)
    (tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_shrinkingEnergy m k z hk hK hz hWidth hScale)

theorem tendsto_shrinkingEnergyLogMassRangeTail (x : ℝ) :
    Tendsto (fun n ↦ ((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y) :
        Measure ℝ).real (Ioi x))
      atTop (𝓝 (poissonSwitchBridgeKuiperTail (x / quadraticRingBridgeScale 0))) :=
  tendsto_measureReal_quadraticRingBridgeRangeLaw_tail le_rfl zero_lt_one
    (tendsto_shrinkingEnergyLogMassRangeLaw m k z hk hK hz hWidth hScale) x

theorem tendsto_shrinkingEnergyBlockMassFluctuationLaw :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringBlockMassFluctuationReadout (k n + 1)
        (Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ))) ∘
        ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one)) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  have hWp (n : ℕ) : 0 < W n := by unfold W; positivity
  have hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity [hWp n]) ?_ hScale
    filter_upwards [hWidth.eventually_ge_atTop (Real.exp 1)] with n hn
    have hLog : 1 ≤ Real.log (W n) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hn
    have hOne : 1 ≤ W n * ‖z n‖ ^ 2 + Real.log (W n) :=
      hLog.trans (le_add_of_nonneg_left (mul_nonneg (hWp n).le (sq_nonneg _)))
    apply div_le_div_of_nonneg_right _ (hWp n).le
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOne)
  have hSmall : Tendsto (fun n ↦ Real.sqrt (((k n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hRatio
  exact tendsto_ringBlockMassFluctuationLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n))
    (fun n ↦ Real.sqrt_pos.mpr (div_pos (by positivity) (hWp n))) hSmall
    (tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_shrinkingEnergy m k z hk hK hz hWidth hScale)

theorem tendsto_shrinkingEnergyScaledBlockMass (j : ∀ n, Fin (k n + 1)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) *
        (((k n + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n) - 1)))
      atTop (𝓝 (⟨gaussianReal 0 (1 / 8 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  simpa only [sub_zero, mul_one] using tendsto_scaledBlockMass_of_fluctuationLaw
    (q := 0) le_rfl zero_lt_one k (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity) _
    (tendsto_shrinkingEnergyBlockMassFluctuationLaw m k z hk hK hz hWidth hScale) j

end

end NHBandPoisson
