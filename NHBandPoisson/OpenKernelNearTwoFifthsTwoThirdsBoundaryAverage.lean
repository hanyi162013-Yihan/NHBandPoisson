module

public import NHBandPoisson.OpenKernelBoundaryWeightControl
public import NHBandPoisson.OpenKernelNearTwoFifthsTwoThirdsWeightedReadout

/-! The boundary weight averages to zero under each fixed endpoint
tilt of the actual varying-radius kernel. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_integral_openPinnedKernel_nearTwoFifths_tiltedBoundaryWeight_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := 2 * openPathTwelfthRootCutoff (W n)
    Tendsto (fun n ↦ ∫ x, openPathTiltedBoundaryWeight (W n) (T n) t x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 0) := by
  intro W T
  let χ (n : ℕ) := openPathTiltedBoundaryWeight (n := m n) (W n) (T n) t
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hp₀ := tendsto_length_div_width_of_twoThirdsWidth m W hW hScale
  have hT (n : ℕ) : 0 ≤ T n :=
    mul_nonneg (by norm_num) (zero_le_one.trans (one_le_openPathTwelfthRootCutoff (hW n)))
  obtain ⟨hJ, hG⟩ := eventually_openKernelBoundaryTilt_tiltedBoundaryWeight_control
    m w hm z hp₀ hB hRadius T hT t
  have hχ (n : ℕ) : Measurable (χ n) := measurable_openPathTiltedBoundaryWeight _ _ _ _
  have hχ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ χ n x := openPathTiltedBoundaryWeight_nonneg _ _ _ _
  have hPT : Tendsto (fun n ↦ p n * T n ^ 2) atTop (𝓝 0) := by
    let U (n : ℕ) := openPathTwelfthRootCutoff (W n)
    have hU (n : ℕ) : 1 ≤ U n := one_le_openPathTwelfthRootCutoff (hW n)
    have h := hScale.const_mul (4 : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun n ↦ mul_nonneg (hp n).le (sq_nonneg _)) (fun n ↦ ?_) h
    have hU₈ := openPathTwelfthRootCutoff_pow_eight (hWp n).le
    have hU₁₂ := openPathTwelfthRootCutoff_pow_twelve (hWp n).le
    change p n * (2 * U n) ^ 2 ≤ 4 * (((m n + 1 : ℕ) : ℝ) / (W n) ^ (2 / 3 : ℝ))
    change U n ^ 8 = _ at hU₈
    change U n ^ 12 = _ at hU₁₂
    unfold p
    rw [← hU₈, ← hU₁₂]
    have hUp : 0 < U n := zero_lt_one.trans_le (hU n)
    have hM : 0 ≤ ((m n + 1 : ℕ) : ℝ) := by positivity
    have hU₂ : 1 ≤ U n ^ 2 := one_le_pow₀ (hU n)
    calc
      _ = (4 * ((m n + 1 : ℕ) : ℝ) / U n ^ 8) / U n ^ 2 := by field_simp [hUp.ne']; ring
      _ ≤ _ := (div_le_self (by positivity) hU₂).trans_eq (by ring)
  have hBound : ∀ᶠ n in atTop, ∀ x : Fin (m n + 1) → ℝ, χ n x ≤
      (1 / p n) * (Real.exp (t * scaledOpenPathEndpoint (W n) x) +
        Real.exp (-t * scaledOpenPathEndpoint (W n) x)) := by
    filter_upwards [hPT.eventually (Iio_mem_nhds zero_lt_one)] with n hn x
    have hΦ : openPathBoundaryWeight (T n) x ≤ 1 / p n :=
      (openPathBoundaryWeight_le (hT n) x).trans ((le_div_iff₀ (hp n)).mpr (by
        rw [mul_comm]
        exact hn.le))
    change openPathBoundaryWeight (T n) x * Real.exp (t * scaledOpenPathEndpoint (W n) x) ≤ _
    exact (mul_le_mul_of_nonneg_right hΦ (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity))
  exact (tendsto_integral_scaledOpenPinnedKernel_nearTwoFifths_of_twoThirdsWidth
    m w hm hw z hScale hB hRadius χ hχ hχ₀ zero_le_one hBound hJ hG).2

end NHBandPoisson
