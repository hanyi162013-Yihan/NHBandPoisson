module

public import NHBandPoisson.RingBlockMassSecondOrderIdentity
public import NHBandPoisson.RingEigenlineLengthEnergySublinearWidth

/-! Near the origin, the left and right participation and entropy
fluctuations have a common quadratic bridge readout. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_ringBlockMassSecondOrderObservation_of_fluctuationLaw
    (m k : ℕ → ℕ) (hK : Tendsto k atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (P : ∀ n, ProbabilityMeasure (RingIncrements (k n + 1)))
    {Q : ProbabilityMeasure C(unitInterval, ℝ)}
    (hPath : Tendsto (fun n ↦ (P n).map (ringBlockMassFluctuationReadout (k n + 1)
      (Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ))) ∘
      ringIncrementPathReadout (k n + 1)
        (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ (P n).map (ringBlockMassSecondOrderObservation (k n) ((m n + 2 : ℕ) : ℝ)))
      atTop (𝓝 (Q.map unitIntervalMassSecondOrderReadout)) := by
  let ℓ (n : ℕ) := k n + 1
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let s (n : ℕ) := Real.sqrt ((ℓ n : ℝ) / W n)
  let c (n : ℕ) := Real.sqrt (W n / (ℓ n : ℝ))
  let F (n : ℕ) := ringBlockMassFluctuationReadout (ℓ n) (s n) ∘ ringIncrementPathReadout (ℓ n) (c n)
  let G (n : ℕ) := ringBlockMassSecondOrderReadout (ℓ n) (s n)
  have hℓ (n : ℕ) : 0 < ℓ n := Nat.succ_pos _
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hℓ n)) (hW n))
  have hS : Tendsto s atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hScale
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have hLen : Tendsto ℓ atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hF (n : ℕ) : Measurable (F n) := ((continuous_ringBlockMassFluctuationReadout (hℓ n) _).comp
    (continuous_ringIncrementPathReadout _ _)).measurable
  have hG (n : ℕ) : Measurable (G n) := (continuous_ringBlockMassSecondOrderReadout _ _).measurable
  have h := tendsto_probabilityMeasure_map_of_varying_readout
    (show Tendsto (fun n ↦ (P n).map (F n)) atTop (𝓝 Q) from hPath)
    G hG unitIntervalMassSecondOrderReadout continuous_unitIntervalMassSecondOrderReadout
    (fun ψ hψ _ _ hx ↦ tendsto_ringBlockMassSecondOrderReadout (ℓ ∘ ψ)
      (fun n ↦ hℓ (ψ n)) (hLen.comp hψ) (fun n ↦ hs (ψ n)) (hS.comp hψ) hx)
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (hG n) (hF n)]
  congr 1
  exact funext fun y ↦ ringBlockMassSecondOrderReadout_eq_observation (k n) (hW n) y

theorem tendsto_rightEigenline_blockMassSecondOrderLaw_of_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringBlockMassSecondOrderObservation (k n) ((m n + 2 : ℕ) : ℝ))) atTop
      (𝓝 ((quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one).map unitIntervalMassSecondOrderReadout)) :=
  tendsto_ringBlockMassSecondOrderObservation_of_fluctuationLaw m k hK hScale _
    (tendsto_lengthEnergyBlockMassFluctuationLaw_of_sublinearWidth m k z hk hK hz hWidth hScale hEnergy)

theorem tendsto_leftEigenline_blockMassSecondOrderLaw_of_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringBlockMassSecondOrderObservation (k n) ((m n + 2 : ℕ) : ℝ))) atTop
      (𝓝 ((quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one).map unitIntervalMassSecondOrderReadout)) := by
  have hNorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    tendsto_rightEigenline_blockMassSecondOrderLaw_of_sublinearWidth m k (fun n ↦ Complex.conjCLE (z n))
      hk hK (fun n ↦ by rw [hNorm]; exact hz n) hWidth hScale (by simpa only [hNorm] using hEnergy)

end NHBandPoisson

