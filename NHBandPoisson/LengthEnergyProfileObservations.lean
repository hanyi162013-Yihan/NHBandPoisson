module

public import NHBandPoisson.UniformShrinkingEnergyEigenlineBridge
public import NHBandPoisson.OriginProfileObservations

/-! Range and normalized mass observations of the conditional bridge in
the wider shrinking spectral window. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

section

variable (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
variable (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
variable (hLog : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
  (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
variable (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0))

include hK hz hWidth hLog hEnergy

theorem tendsto_lengthEnergyLogMassRangeLaw :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y))
      atTop (𝓝 (quadraticRingBridgeRangeLaw 0 le_rfl zero_lt_one)) :=
  tendsto_ringLogMassRangeLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n)) (fun _ ↦ Real.sqrt_nonneg _)
    (tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy m k z hk hK hz hWidth hLog hEnergy)

theorem tendsto_lengthEnergyLogMassRangeTail (x : ℝ) :
    Tendsto (fun n ↦ ((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y) :
        Measure ℝ).real (Ioi x))
      atTop (𝓝 (poissonSwitchBridgeKuiperTail (x / quadraticRingBridgeScale 0))) :=
  tendsto_measureReal_quadraticRingBridgeRangeLaw_tail le_rfl zero_lt_one
    (tendsto_lengthEnergyLogMassRangeLaw m k z hk hK hz hWidth hLog hEnergy) x

theorem tendsto_lengthEnergyBlockMassFluctuationLaw :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringBlockMassFluctuationReadout (k n + 1)
        (Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ))) ∘
        ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one)) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  have hWp (n : ℕ) : 0 < W n := by unfold W; positivity
  have hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity [hWp n]) ?_ hLog
    filter_upwards [hWidth.eventually_ge_atTop (Real.exp 1)] with n hn
    have hLog₁ : 1 ≤ Real.log (W n) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hn
    apply div_le_div_of_nonneg_right _ (hWp n).le
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hLog₁)
  have hSmall : Tendsto (fun n ↦ Real.sqrt (((k n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hRatio
  exact tendsto_ringBlockMassFluctuationLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n))
    (fun n ↦ Real.sqrt_pos.mpr (div_pos (by positivity) (hWp n))) hSmall
    (tendsto_rightEigenlineInterpolatedLogMassPathLaw_of_length_mul_energy m k z hk hK hz hWidth hLog hEnergy)

theorem tendsto_lengthEnergyScaledBlockMass (j : ∀ n, Fin (k n + 1)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) *
        (((k n + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n) - 1)))
      atTop (𝓝 (⟨gaussianReal 0 (1 / 8 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  simpa only [sub_zero, mul_one] using tendsto_scaledBlockMass_of_fluctuationLaw
    (q := 0) le_rfl zero_lt_one k (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity) _
    (tendsto_lengthEnergyBlockMassFluctuationLaw m k z hk hK hz hWidth hLog hEnergy) j

end

end NHBandPoisson
