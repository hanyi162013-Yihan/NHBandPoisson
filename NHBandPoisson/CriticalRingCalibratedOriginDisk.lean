module

public import NHBandPoisson.CriticalRingEquidistributionCounts
public import NHBandPoisson.OriginExpectedDiskCount
public import NHBandPoisson.OriginDensityLimit

/-! Shrinking disks with a prescribed positive expected eigenvalue count
give unconditional windows for the critical block-mass conclusion. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_logSize_div_width_of_bounded_lengthWidthRatio
    (W L : ℕ → ℕ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 < L n)
    (hWidth : Tendsto (fun n ↦ (W n : ℝ)) atTop atTop)
    {A : ℝ} (hScale : ∀ᶠ n in atTop, (L n : ℝ) / (W n : ℝ) ≤ A) :
    Tendsto (fun n ↦ Real.log (((W n * L n : ℕ) : ℝ)) / (W n : ℝ)) atTop (𝓝 0) := by
  have hLog : Tendsto (fun w : ℝ ↦ Real.log w / w) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hUpper : Tendsto (fun n ↦ 3 * (Real.log (W n : ℝ) / (W n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (hLog.const_mul 3).comp hWidth
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (Real.log_nonneg (by exact_mod_cast Nat.mul_pos (hW n) (hL n))) (Nat.cast_nonneg _)) ?_ hUpper
  filter_upwards [hScale, hWidth.eventually (eventually_ge_atTop A)] with n hn hAn
  have hw : 0 < (W n : ℝ) := Nat.cast_pos.mpr (hW n)
  have hLw : (L n : ℝ) ≤ (W n : ℝ) ^ 2 := by
    have h := (div_le_iff₀ hw).mp hn
    simpa only [pow_two] using h.trans (mul_le_mul_of_nonneg_right hAn hw.le)
  have hN : (((W n * L n : ℕ) : ℝ)) ≤ (W n : ℝ) ^ 3 := by
    rw [Nat.cast_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left hLw hw.le
  have he := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (hW n) (hL n))) hN
  rw [Real.log_pow] at he
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) hw.le

theorem exists_calibratedOriginRingDisks (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {A : ℝ} (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ) ≤ A)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3 / (4 * Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2 / Real.sqrt ((((m n + 2) * (k n + 1) : ℕ) : ℝ))) ∧
      ∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n + 2) (k n + 1))).real (ball 0 (r n)) = τ := by
  let W (n : ℕ) := m n + 2
  let L (n : ℕ) := k n + 1
  let D (n : ℕ) := (finiteRingDensity (W n) (L n) 0).toReal
  have hW (n : ℕ) : 0 < W n := by unfold W; omega
  have hL (n : ℕ) : 0 < L n := Nat.succ_pos _
  have hLog := tendsto_logSize_div_width_of_bounded_lengthWidthRatio W L hW hL hWidth hScale
  have hNat := (tendsto_natCast_atTop_iff (R := ℝ)).mp hWidth
  have hD : Tendsto D atTop (𝓝 (1 / Real.pi)) :=
    tendsto_finiteRingDensity_at_zero_of_logSize m k hNat (Eventually.of_forall hk) hLog
  have hThreshold : 1 / (2 * Real.pi) < 1 / Real.pi :=
    one_div_lt_one_div_of_lt Real.pi_pos (by linarith only [Real.pi_pos])
  have hExists (n : ℕ) : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2 / Real.sqrt (((W n * L n : ℕ) : ℝ)) ∧
      (1 / (2 * Real.pi) ≤ D n → 0 < r ∧
        (expectedSpectrum (matrixLaw (W n) (L n))).real (ball 0 r) = τ) := by
    by_cases h : 1 / (2 * Real.pi) ≤ D n
    · obtain ⟨r, hr, hR, he⟩ := exists_origin_disk_expected_count (hW n) (hk n) h hτ hτ'
      exact ⟨r, hr.le, hR, fun _ ↦ ⟨hr, he⟩⟩
    · exact ⟨0, le_rfl, by positivity, fun hn ↦ (h hn).elim⟩
  choose r hr hR hCal using hExists
  exact ⟨r, fun n ↦ ⟨hr n, hR n⟩,
    (hD.eventually (Ioi_mem_nhds hThreshold)).mono fun n hn ↦ hCal n (le_of_lt hn)⟩

theorem exists_calibratedOriginRingDisks_no_blockEquidistributedEigenline
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio : ℝ} (hRatioPos : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3 / (4 * Real.exp 24))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSmall : Tendsto ε atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2 / Real.sqrt ((((m n + 2) * (k n + 1) : ℕ) : ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n + 2) (k n + 1))).real (ball 0 (r n)) = τ) ∧
      Tendsto (fun n ↦ (matrixLaw (m n + 2) (k n + 1)).real
        (eigenlineWindowFailures (ball 0 (r n))
          (blockEquidistributedLineMarks (m n + 2) (k n + 1) (ε n))ᶜ)) atTop (𝓝 0) := by
  let W (n : ℕ) := m n + 2
  let L (n : ℕ) := k n + 1
  have hScale : ∀ᶠ n in atTop, ((L n : ℕ) : ℝ) / ((W n : ℕ) : ℝ) ≤ ratio + 1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right ratio zero_lt_one))).mono fun _ hn ↦ hn.le
  obtain ⟨r, hR, hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hScale hτ hτ'
  refine ⟨r, hR, hCount, ?_⟩
  have hW (n : ℕ) : 2 ≤ W n := by dsimp [W]; omega
  have hLp (n : ℕ) : 0 < L n := Nat.succ_pos _
  have hR₁ (n : ℕ) : r n ≤ 1 := by
    apply radius_le_one_of_le_two_div_sqrt_size _ (hR n).2
    exact (hk n).trans (Nat.le_mul_of_pos_left (L n) (by have := hW n; omega))
  have hE (n : ℕ) : ((L n : ℕ) : ℝ) * r n ^ 2 ≤ 2 := by
    have hw : (2 : ℝ) ≤ W n := by exact_mod_cast hW n
    have he := length_mul_sq_le_of_le_two_div_sqrt_size (by have := hW n; omega)
      (hLp n) (hR n).1 (hR n).2
    exact he.trans ((div_le_iff₀ (zero_lt_two.trans_le hw)).mpr (by linarith only [hw]))
  apply tendsto_matrixLaw_exists_blockEquidistributed_in_window_zero m k hk hK hWidth hRatioPos
    (by norm_num : (0 : ℝ) ≤ 2) hRatio r (fun n ↦ (hR n).1) hR₁ (Eventually.of_forall hE)
    hε hSmall (fun n ↦ ball 0 (r n)) (fun _ ↦ measurableSet_ball)
    (fun _ _ hz ↦ (mem_ball_zero_iff.mp hz).le) hτ.le
  filter_upwards [hCount] with n hn
  rw [← expectedSpectrum_real_eq_integral_scaledBandWindowCount _ measurableSet_ball, hn.2]

end NHBandPoisson
