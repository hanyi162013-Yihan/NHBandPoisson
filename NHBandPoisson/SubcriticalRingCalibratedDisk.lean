module

public import NHBandPoisson.SubcriticalRingWindowMaximum
public import NHBandPoisson.CriticalRingCalibratedOriginDisk
public import NHBandPoisson.PinnedSpectralCoordinate

/-! At a prescribed positive expected count, near-origin subcritical
windows have the centered bridge maximum as their marked-count law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W L : ℕ}

theorem rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum
    {U : Set ℂ} (hU : MeasurableSet U) :
    rightEigenpairCountingMeasure W L (U ×ˢ univ) = expectedSpectrum (matrixLaw W L) U := by
  let f : ℂ → ℝ≥0∞ := U.indicator 1
  have hF : Measurable f := measurable_const.indicator hU
  have h := lintegral_rightEigenpairCountingMeasure_fst (W := W) (ℓ := L) hF
  have he (p : EigenpairMark W L) :
      f p.1 = (U ×ˢ (univ : Set (BandMatrix W L))).indicator (1 : EigenpairMark W L → ℝ≥0∞) p := by
    by_cases hp : p.1 ∈ U <;> simp [f, hp]
  simp_rw [he] at h
  rw [lintegral_indicator_one (hU.prod MeasurableSet.univ), lintegral_indicator_one hU] at h
  exact h

theorem leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum
    {U : Set ℂ} (hU : MeasurableSet U) :
    leftEigenpairCountingMeasure W L (U ×ˢ univ) = expectedSpectrum (matrixLaw W L) U := by
  have h := indexedLeftEigenpairCountingMeasure_prod_univ (matrixLaw W L) hU
  change leftEigenpairCountingMeasure W L (U ×ˢ univ) =
    rightEigenpairCountingMeasure W L (U ×ˢ univ) at h
  exact h.trans (rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum hU)

theorem exists_calibratedOriginRingDisks_of_sublinearWidth_countingMeasure_cdf
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3 / (4 * Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2 / Real.sqrt ((((m n + 2) * (k n + 1) : ℕ) : ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n + 2) (k n + 1))).real (ball 0 (r n)) = τ) ∧
      let F (a : ℝ) := τ * cdf (quadraticRingCenteredBridgeNormLaw 0 le_rfl zero_lt_one : Measure ℝ) a
      let A (n : ℕ) (a : ℝ) := blockEquidistributedLineMarks (m n + 2) (k n + 1)
        (a * Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)))
      TendstoUniformly (fun n a ↦ (rightEigenpairCountingMeasure (m n + 2) (k n + 1)).real
        (ball 0 (r n) ×ˢ A n a)) F atTop ∧
      TendstoUniformly (fun n a ↦ (leftEigenpairCountingMeasure (m n + 2) (k n + 1)).real
        (ball 0 (r n) ×ˢ A n a)) F atTop := by
  have hBound : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ 1 :=
    (hScale.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  obtain ⟨r, hr, hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hBound hτ hτ'
  refine ⟨r, hr, hCount, ?_⟩
  let W (n : ℕ) := m n + 2
  let L (n : ℕ) := k n + 1
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; omega
  have hL (n : ℕ) : 0 < L n := Nat.succ_pos _
  have hR₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRate : Tendsto (fun n ↦ 4 / (W n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hWidth).const_mul (4 : ℝ))
  have hR₀ : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * r n ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun n ↦ length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (hL n) (hr n).1 (hr n).2) hRate
  let F (a : ℝ) := τ * cdf (quadraticRingCenteredBridgeNormLaw 0 le_rfl zero_lt_one : Measure ℝ) a
  let A (n : ℕ) (a : ℝ) := blockEquidistributedLineMarks (m n + 2) (k n + 1)
    (a * Real.sqrt (((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)))
  let FR (n : ℕ) (a : ℝ) := (rightEigenpairCountingMeasure (m n + 2) (k n + 1)).real
    (ball 0 (r n) ×ˢ A n a)
  let FL (n : ℕ) (a : ℝ) := (leftEigenpairCountingMeasure (m n + 2) (k n + 1)).real
    (ball 0 (r n) ×ˢ A n a)
  have hBoth (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, (∀ a, dist (F a) (FR n a) < ε) ∧ (∀ a, dist (F a) (FL n a) < ε) := by
    let η := ε / (τ + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [hCount, eventually_countingMeasure_blockMaximum_cdf
      m k hk hK hWidth hScale r (fun n ↦ (hr n).1) hR₁ hR₀ hη] with n hn hB
    have hR := congrArg ENNReal.toReal
      (rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (W := W n) (L := L n)
        (U := ball 0 (r n)) measurableSet_ball)
    have hL' := congrArg ENNReal.toReal
      (leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (W := W n) (L := L n)
        (U := ball 0 (r n)) measurableSet_ball)
    change (rightEigenpairCountingMeasure (W n) (L n)).real (ball 0 (r n) ×ˢ univ) =
      (expectedSpectrum (matrixLaw (W n) (L n))).real (ball 0 (r n)) at hR
    change (leftEigenpairCountingMeasure (W n) (L n)).real (ball 0 (r n) ×ˢ univ) =
      (expectedSpectrum (matrixLaw (W n) (L n))).real (ball 0 (r n)) at hL'
    rw [hn.2] at hR hL'
    have hSmall : η * τ < ε := by
      calc
        η * τ < η * (τ + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hη
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hFor (a : ℝ) := hB (ball 0 (r n)) measurableSet_ball
      (fun z hz ↦ (mem_ball_zero_iff.mp hz).le) a
    dsimp only at hFor
    rw [hR, hL'] at hFor
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · dsimp only [F]
      rw [Real.dist_eq, abs_sub_comm, mul_comm τ]
      exact (hFor a).1.trans_lt hSmall
    · dsimp only [F]
      rw [Real.dist_eq, abs_sub_comm, mul_comm τ]
      exact (hFor a).2.trans_lt hSmall
  exact ⟨Metric.tendstoUniformly_iff.mpr (fun ε hε ↦ (hBoth ε hε).mono fun _ hn ↦ hn.1),
    Metric.tendstoUniformly_iff.mpr (fun ε hε ↦ (hBoth ε hε).mono fun _ hn ↦ hn.2)⟩

end NHBandPoisson

