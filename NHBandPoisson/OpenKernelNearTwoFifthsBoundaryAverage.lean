module

public import NHBandPoisson.OpenKernelBoundaryWeightControl

/-! The boundary weight averages to zero under each fixed endpoint
tilt of the actual varying-radius kernel. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_integral_openPinnedKernel_nearTwoFifths_tiltedBoundaryWeight
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := 2 * openPathTenthRootCutoff (W n)
    Tendsto (fun n ↦ ∫ x, openPathTiltedBoundaryWeight (W n) (T n) t x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 0) := by
  intro W T
  let χ (n : ℕ) := openPathTiltedBoundaryWeight (n := m n) (W n) (T n) t
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hp₀ := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hT (n : ℕ) : 0 ≤ T n :=
    mul_nonneg (by norm_num) (zero_le_one.trans (one_le_openPathTenthRootCutoff (hW n)))
  obtain ⟨hJ, hG⟩ := eventually_openKernelBoundaryTilt_tiltedBoundaryWeight_control
    m w hm z hp₀ hB hRadius T hT t
  have hχ (n : ℕ) : Measurable (χ n) := measurable_openPathTiltedBoundaryWeight _ _ _ _
  have hχ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ χ n x := openPathTiltedBoundaryWeight_nonneg _ _ _ _
  have hPT : Tendsto (fun n ↦ p n * T n ^ 2) atTop (𝓝 0) := by
    let U (n : ℕ) := openPathTenthRootCutoff (W n)
    have hU (n : ℕ) : 1 ≤ U n := one_le_openPathTenthRootCutoff (hW n)
    have h := hScale.const_mul (4 : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun n ↦ mul_nonneg (hp n).le (sq_nonneg _)) (fun n ↦ ?_) h
    have hU₆ := openPathTenthRootCutoff_pow_six (hWp n).le
    have hU₁₀ := openPathTenthRootCutoff_pow_ten (hWp n).le
    change p n * (2 * U n) ^ 2 ≤ 4 * (((m n + 1 : ℕ) : ℝ) / (W n) ^ (3 / 5 : ℝ))
    change U n ^ 6 = _ at hU₆
    change U n ^ 10 = _ at hU₁₀
    unfold p
    rw [← hU₆, ← hU₁₀]
    have hUp : 0 < U n := zero_lt_one.trans_le (hU n)
    have hM : 0 ≤ ((m n + 1 : ℕ) : ℝ) := by positivity
    have hU₂ : 1 ≤ U n ^ 2 := one_le_pow₀ (hU n)
    calc
      _ = (4 * ((m n + 1 : ℕ) : ℝ) / U n ^ 6) / U n ^ 2 := by field_simp [hUp.ne']; ring
      _ ≤ _ := (div_le_self (by positivity) hU₂).trans_eq (by ring)
  have hBound : ∀ᶠ n in atTop, ∀ x : Fin (m n + 1) → ℝ, χ n x ≤
      1 * Real.exp (|t| * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|)) / p n := by
    filter_upwards [hPT.eventually (Iio_mem_nhds zero_lt_one)] with n hn x
    have hΦ : openPathBoundaryWeight (T n) x ≤ 1 / p n :=
      (openPathBoundaryWeight_le (hT n) x).trans ((le_div_iff₀ (hp n)).mpr (by
        rw [mul_comm]
        exact hn.le))
    have hE : Real.exp (t * scaledOpenPathEndpoint (W n) x) ≤
        Real.exp (|t| * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|)) := by
      apply Real.exp_le_exp.mpr
      refine (le_abs_self _).trans ?_
      rw [abs_mul, scaledOpenPathEndpoint, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))) (abs_nonneg _)
    change openPathBoundaryWeight (T n) x * Real.exp (t * scaledOpenPathEndpoint (W n) x) ≤ _
    exact (mul_le_mul hΦ hE (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  exact (tendsto_integral_scaledOpenPinnedKernel_nearTwoFifths_of_threeFifthsWidth
    m w hw z hScale hB hRadius χ hχ hχ₀ zero_le_one (abs_nonneg _) hBound hJ hG).2

end NHBandPoisson
