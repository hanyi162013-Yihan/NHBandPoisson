module

public import NHBandPoisson.RingEigenlineBoundedWidthWeakLimits
public import NHBandPoisson.WeakLimitQuadraticTests

/-! The two Radon–Nikodym densities between a critical eigenline
log-profile limit and the Brownian bridge have finite second moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_rnDeriv_sq_bounds_rightEigenlineLogMassPathWeakLimits
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one : Measure C(unitInterval, ℝ))
    ∃ C > (0 : ℝ), ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ {R : ProbabilityMeasure C(unitInterval, ℝ)},
      Tendsto (P ∘ ψ) atTop (𝓝 R) →
      (∫⁻ f, ENNReal.ofReal (((R : Measure C(unitInterval, ℝ)).rnDeriv Q f).toReal ^ 2) ∂Q) ≤ ENNReal.ofReal (C ^ 2) ∧
      (∫⁻ f, ENNReal.ofReal ((Q.rnDeriv (R : Measure C(unitInterval, ℝ)) f).toReal ^ 2) ∂(R : Measure C(unitInterval, ℝ))) ≤
        ENNReal.ofReal (C ^ 2) := by
  dsimp only
  obtain ⟨hQ, _, C, hC, d, hd, hTests⟩ := exists_comparisons_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  obtain ⟨_, _, hEvent⟩ := exists_comparison_rightEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  refine ⟨C, hC, fun {ψ} hψ {R} hR ↦ ?_⟩
  let Q := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
  let Z := C(unitInterval, ℝ)
  have hψT := hψ.tendsto_atTop
  obtain ⟨hRAC, hQAC, _⟩ := hEvent hψ hR
  have hBound (g : BoundedContinuousFunction Z ℝ) :=
    abs_integral_comparison_of_tendsto_probabilityMeasure hR (hQ.comp hψT) (hd.comp hψT) g
      ((hψT.eventually hTests).mono fun _ hn ↦
        hn g g.continuous.measurable ‖g‖ (norm_nonneg _) (fun f ↦ by
          simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm g f))
  exact ⟨lintegral_rnDeriv_sq_le_of_continuous_tests (R : Measure Z) (Q : Measure Z) hRAC hC.le
    (fun g ↦ (hBound g).1),
    lintegral_rnDeriv_sq_le_of_continuous_tests (Q : Measure Z) (R : Measure Z) hQAC hC.le
      (fun g ↦ (hBound g).2)⟩

theorem exists_rnDeriv_sq_bounds_leftEigenlineLogMassPathWeakLimits
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let P (n : ℕ) := (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one : Measure C(unitInterval, ℝ))
    ∃ C > (0 : ℝ), ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ {R : ProbabilityMeasure C(unitInterval, ℝ)},
      Tendsto (P ∘ ψ) atTop (𝓝 R) →
      (∫⁻ f, ENNReal.ofReal (((R : Measure C(unitInterval, ℝ)).rnDeriv Q f).toReal ^ 2) ∂Q) ≤ ENNReal.ofReal (C ^ 2) ∧
      (∫⁻ f, ENNReal.ofReal ((Q.rnDeriv (R : Measure C(unitInterval, ℝ)) f).toReal ^ 2) ∂(R : Measure C(unitInterval, ℝ))) ≤
        ENNReal.ofReal (C ^ 2) := by
  have hNorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    exists_rnDeriv_sq_bounds_rightEigenlineLogMassPathWeakLimits
      m k (fun n ↦ Complex.conjCLE (z n)) hk hK (fun n ↦ by rw [hNorm]; exact hz n)
      hWidth hA hB hScale (by simpa only [hNorm] using hEnergy)

end NHBandPoisson
