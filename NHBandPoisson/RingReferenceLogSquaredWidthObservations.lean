module

public import NHBandPoisson.PinnedRingGibbsLogSquaredWidthLimit
public import NHBandPoisson.RingLogMassRangeKuiperLaw
public import NHBandPoisson.RingBlockMassSiteLimit

/-! Range and normalized block mass limits in the wider window
from the clipped Gaussian comparison. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_positiveRingReferenceLogMassRangeLaw_of_logSquaredWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.log (W n:ℝ))^2/(W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*ringLogMassRange y))
      atTop (𝓝 (quadraticRingBridgeRangeLaw (‖z‖^2) (sq_nonneg ‖z‖) hBulk)) :=
  tendsto_ringLogMassRangeLaw_of_path (fun _ ↦ Nat.zero_lt_succ _) (fun _ ↦ Real.sqrt_nonneg _)
    (tendsto_positiveRingReferenceInterpolatedPathLaw_of_logSquaredWidth z hBulk k W hk hK a hW hWidth hScale)

theorem tendsto_positiveRingReferenceLogMassRangeTail_of_logSquaredWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.log (W n:ℝ))^2/(W n:ℝ)) atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun n ↦ ((positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*ringLogMassRange y) : Measure ℝ).real (Ioi x))
      atTop (𝓝 (poissonSwitchBridgeKuiperTail (x/quadraticRingBridgeScale (‖z‖^2)))) :=
  tendsto_measureReal_quadraticRingBridgeRangeLaw_tail (sq_nonneg ‖z‖) hBulk
    (tendsto_positiveRingReferenceLogMassRangeLaw_of_logSquaredWidth z hBulk k W hk hK a hW hWidth hScale) x

theorem tendsto_positiveRingReferenceBlockMassFluctuationLaw_of_logSquaredWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.log (W n:ℝ))^2/(W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (ringBlockMassFluctuationReadout (k n+1) (Real.sqrt (((k n+1:ℕ):ℝ)/(W n:ℝ))) ∘
        ringIncrementPathReadout (k n+1) (Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingCenteredBridgeLaw (‖z‖^2) (sq_nonneg ‖z‖) hBulk)) := by
  have hW₁ (n : ℕ) : (31:ℝ) ≤ W n := by exact_mod_cast hW n
  have hWp (n : ℕ) : 0 < (W n:ℝ) := by linarith [hW₁ n]
  have hLog (n : ℕ) : 1 ≤ Real.log (W n:ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith [hW₁ n]))
  have hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity [hWp n]) (fun n ↦ ?_) hScale
    apply div_le_div_of_nonneg_right _ (hWp n).le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hLog n))
  have hSmall : Tendsto (fun n ↦ Real.sqrt (((k n+1:ℕ):ℝ)/(W n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hRatio
  exact tendsto_ringBlockMassFluctuationLaw_of_path (fun n ↦ Nat.zero_lt_succ (k n))
    (fun n ↦ Real.sqrt_pos.mpr (div_pos (by positivity) (hWp n))) hSmall
    (tendsto_positiveRingReferenceInterpolatedPathLaw_of_logSquaredWidth z hBulk k W hk hK a hW hWidth hScale)

theorem tendsto_positiveRingReferenceScaledBlockMass_of_logSquaredWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.log (W n:ℝ))^2/(W n:ℝ)) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*
        (((k n+1:ℕ):ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n)-1)))
      atTop (𝓝 (⟨gaussianReal 0 (1/(8*(1-‖z‖^2)):ℝ).toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_positiveRingReferenceScaledBlockMass_of_fluctuationLaw z hBulk k W a hW
    (tendsto_positiveRingReferenceBlockMassFluctuationLaw_of_logSquaredWidth z hBulk k W hk hK a hW hWidth hScale) j

end NHBandPoisson
