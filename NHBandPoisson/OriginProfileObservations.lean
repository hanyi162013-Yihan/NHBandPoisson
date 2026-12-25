module

public import NHBandPoisson.OriginPinnedProfileLaw
public import NHBandPoisson.RingBlockMassSiteLimit
public import NHBandPoisson.RingLogMassRangeKuiperLaw

/-! The origin log-mass range and normalized block-mass fluctuations. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_originLogMassRangeLaw
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y))
      atTop (𝓝 (quadraticRingBridgeRangeLaw 0 le_rfl zero_lt_one)) :=
  tendsto_ringLogMassRangeLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n)) (fun _ ↦ Real.sqrt_nonneg _)
    (tendsto_originPinnedIncrementInterpolatedPathLaw m k hk hK hW hWidth hScale)

theorem tendsto_originLogMassRangeTail
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n ↦ ((originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) * ringLogMassRange y) :
        Measure ℝ).real (Ioi x))
      atTop (𝓝 (poissonSwitchBridgeKuiperTail (x / quadraticRingBridgeScale 0))) :=
  tendsto_measureReal_quadraticRingBridgeRangeLaw_tail le_rfl zero_lt_one
    (tendsto_originLogMassRangeLaw m k hk hK hW hWidth hScale) x

theorem tendsto_originBlockMassFluctuationLaw
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (ringBlockMassFluctuationReadout (k n + 1) (Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ))) ∘
        ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one)) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  have hW₁ (n : ℕ) : (65 : ℝ) ≤ W n := by
    unfold W
    exact_mod_cast hW n
  have hWp (n : ℕ) : 0 < W n := by linarith only [hW₁ n]
  have hLog (n : ℕ) : 1 ≤ Real.log (W n) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith only [hW₁ n]))
  have hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity [hWp n]) (fun n ↦ ?_) hScale
    apply div_le_div_of_nonneg_right _ (hWp n).le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hLog n))
  have hSmall : Tendsto (fun n ↦ Real.sqrt (((k n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hRatio
  exact tendsto_ringBlockMassFluctuationLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n))
    (fun n ↦ Real.sqrt_pos.mpr (div_pos (by positivity) (hWp n))) hSmall
    (tendsto_originPinnedIncrementInterpolatedPathLaw m k hk hK hW hWidth hScale)

theorem tendsto_originScaledBlockMass
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (j : ∀ n, Fin (k n + 1)) :
    Tendsto (fun n ↦ (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (fun y ↦ Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)) *
        (((k n + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n) - 1)))
      atTop (𝓝 (⟨gaussianReal 0 (1 / 8 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  simpa only [sub_zero, mul_one] using tendsto_scaledBlockMass_of_fluctuationLaw
    (q := 0) le_rfl zero_lt_one k (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity) _
    (tendsto_originBlockMassFluctuationLaw m k hk hK hW hWidth hScale) j

end NHBandPoisson
