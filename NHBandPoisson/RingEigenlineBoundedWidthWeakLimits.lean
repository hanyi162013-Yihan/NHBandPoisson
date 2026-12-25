module

public import NHBandPoisson.RingEigenlineBoundedWidthTightness
public import NHBandPoisson.WeakLimitFromUniformEventBounds

/-! At bounded length-to-width and length-times-energy, every weak
subsequential limit of the scaled eigenline paths is mutually absolutely
continuous with the variance-rate (3/2) Brownian bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem exists_comparison_rightEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))
    let Q := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
    ∃ C > (0 : ℝ), ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ {R : ProbabilityMeasure C(unitInterval, ℝ)},
      Tendsto (P ∘ ψ) atTop (𝓝 R) →
        ((R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ))) ∧
        ((Q : Measure C(unitInterval, ℝ)) ≪ (R : Measure C(unitInterval, ℝ))) ∧
          ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
            (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real U) ∧
            (Q : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((R : Measure C(unitInterval, ℝ)).real U) := by
  dsimp only
  obtain ⟨hQ, C, hC, d, hd, h⟩ := exists_comparison_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  refine ⟨C, hC, fun {ψ} hψ {R} hR ↦ ?_⟩
  have hψT := hψ.tendsto_atTop
  have hUp (U : Set C(unitInterval, ℝ)) (hU : MeasurableSet U) :=
    measureReal_le_sqrt_of_tendsto hR (hQ.comp hψT) hC.le (hd.comp hψT)
      (hψT.eventually (h.mono fun _ hn V hV ↦ (hn V hV).1)) hU
  have hDown (U : Set C(unitInterval, ℝ)) (hU : MeasurableSet U) :=
    measureReal_le_sqrt_of_tendsto (hQ.comp hψT) hR hC.le (hd.comp hψT)
      (hψT.eventually (h.mono fun _ hn V hV ↦ (hn V hV).2)) hU
  exact ⟨absolutelyContinuous_of_measureReal_le_sqrt hUp,
    absolutelyContinuous_of_measureReal_le_sqrt hDown, fun U hU ↦ ⟨hUp U hU, hDown U hU⟩⟩

theorem exists_comparison_leftEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let P (n : ℕ) := (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))
    let Q := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
    ∃ C > (0 : ℝ), ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ {R : ProbabilityMeasure C(unitInterval, ℝ)},
      Tendsto (P ∘ ψ) atTop (𝓝 R) →
        ((R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ))) ∧
        ((Q : Measure C(unitInterval, ℝ)) ≪ (R : Measure C(unitInterval, ℝ))) ∧
          ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
            (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real U) ∧
            (Q : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((R : Measure C(unitInterval, ℝ)).real U) := by
  have hNorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    exists_comparison_rightEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
      m k (fun n ↦ Complex.conjCLE (z n)) hk hK (fun n ↦ by rw [hNorm]; exact hz n)
      hWidth hA hB hScale (by simpa only [hNorm] using hEnergy)

theorem exists_bound_rightEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))
    let Q := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
    ∃ C > (0 : ℝ), ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ {R : ProbabilityMeasure C(unitInterval, ℝ)},
      Tendsto (P ∘ ψ) atTop (𝓝 R) →
        ((R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ))) ∧
          ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
            (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real U) := by
  obtain ⟨C, hC, h⟩ := exists_comparison_rightEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  refine ⟨C, hC, fun {ψ} hψ {R} hR ↦ ?_⟩
  obtain ⟨hAC, _, hEvent⟩ := h hψ hR
  exact ⟨hAC, fun U hU ↦ (hEvent U hU).1⟩

theorem exists_bound_leftEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let P (n : ℕ) := (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))
    let Q := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
    ∃ C > (0 : ℝ), ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ {R : ProbabilityMeasure C(unitInterval, ℝ)},
      Tendsto (P ∘ ψ) atTop (𝓝 R) →
        ((R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ))) ∧
          ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
            (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real U) := by
  have hNorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    exists_bound_rightEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
      m k (fun n ↦ Complex.conjCLE (z n)) hk hK (fun n ↦ by rw [hNorm]; exact hz n)
      hWidth hA hB hScale (by simpa only [hNorm] using hEnergy)

end NHBandPoisson
