module

public import NHBandPoisson.SubcriticalRingWindowMixedMoments
public import NHBandPoisson.SubcriticalRingCalibratedDisk

/-! A single family of calibrated origin disks has the expected
limiting mixed-power sum for every fixed pair of degrees. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_calibratedOriginRingDisks_of_sublinearWidth_secondOrder_mixedPower
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∀ a b : ℕ,
        let A (n : ℕ) := ball (0:ℂ) (r n) ×ˢ (univ : Set (BandMatrix (m n+2) (k n+1)))
        let c := centeredBridgeEnergyMixedMomentAtOrigin a b
        Tendsto (fun n ↦ ∫ p in A n, markedBlockMassSecondOrderMixedPower a b p.2
          ∂rightEigenpairCountingMeasure (m n+2) (k n+1)) atTop (𝓝 (c*τ)) ∧
        Tendsto (fun n ↦ ∫ p in A n, markedBlockMassSecondOrderMixedPower a b p.2
          ∂leftEigenpairCountingMeasure (m n+2) (k n+1)) atTop (𝓝 (c*τ)) := by
  have hBound : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ 1 :=
    (hScale.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  obtain ⟨r,hr,hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hBound hτ hτ'
  refine ⟨r,hr,hCount,?_⟩
  let W (n : ℕ) := m n+2
  let ℓ (n : ℕ) := k n+1
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; omega
  have hℓ (n : ℕ) : 0 < ℓ n := Nat.succ_pos _
  have hR₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRate : Tendsto (fun n ↦ 4/(W n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hWidth).const_mul (4:ℝ))
  have hR₀ : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*r n^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun n ↦ length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (hℓ n) (hr n).1 (hr n).2) hRate
  intro a b
  let c := centeredBridgeEnergyMixedMomentAtOrigin a b
  let A (n : ℕ) := ball (0:ℂ) (r n) ×ˢ (univ : Set (BandMatrix (W n) (ℓ n)))
  let μ (n : ℕ) := rightEigenpairCountingMeasure (W n) (ℓ n)
  let ν (n : ℕ) := leftEigenpairCountingMeasure (W n) (ℓ n)
  let FR (n : ℕ) := ∫ p in A n, markedBlockMassSecondOrderMixedPower a b p.2 ∂μ n
  let FL (n : ℕ) := ∫ p in A n, markedBlockMassSecondOrderMixedPower a b p.2 ∂ν n
  have hBoth (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, dist (FR n) (c*τ) < ε ∧ dist (FL n) (c*τ) < ε := by
    let η := ε/(τ+1)
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [hCount,eventually_countingMeasure_blockMassSecondOrder_mixedPower m k
      hk hK hWidth hScale r (fun n ↦ (hr n).1) hR₁ hR₀ a b hη] with n hn hCmp
    have hSmall : η*τ < ε := by
      calc
        η*τ < η*(τ+1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hη
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hR : (μ n).real (A n) = τ := by
      change (rightEigenpairCountingMeasure (W n) (ℓ n)
        (ball 0 (r n) ×ˢ univ)).toReal = _
      rw [rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum measurableSet_ball]
      exact hn.2
    have hL : (ν n).real (A n) = τ := by
      change (leftEigenpairCountingMeasure (W n) (ℓ n)
        (ball 0 (r n) ×ˢ univ)).toReal = _
      rw [leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum measurableSet_ball]
      exact hn.2
    have h := hCmp (ball 0 (r n)) measurableSet_ball (fun z hz ↦ (mem_ball_zero_iff.mp hz).le)
    have hR' : |FR n-c*(μ n).real (A n)| ≤ η*(μ n).real (A n) := h.1.2
    have hL' : |FL n-c*(ν n).real (A n)| ≤ η*(ν n).real (A n) := h.2.2
    rw [hR] at hR'
    rw [hL] at hL'
    exact ⟨by rw [Real.dist_eq]; exact hR'.trans_lt hSmall,
      by rw [Real.dist_eq]; exact hL'.trans_lt hSmall⟩
  exact ⟨Metric.tendsto_nhds.mpr (fun ε hε ↦ (hBoth ε hε).mono fun _ h ↦ h.1),
    Metric.tendsto_nhds.mpr (fun ε hε ↦ (hBoth ε hε).mono fun _ h ↦ h.2)⟩

end NHBandPoisson
