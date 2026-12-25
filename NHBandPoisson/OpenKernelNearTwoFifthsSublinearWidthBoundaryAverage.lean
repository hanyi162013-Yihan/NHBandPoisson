module

public import NHBandPoisson.OpenKernelBoundaryWeightControl
public import NHBandPoisson.OpenKernelNearTwoFifthsSublinearWidthWeightedReadout

/-! The boundary weight averages to zero under each fixed endpoint
tilt of the actual varying-radius kernel. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_integral_openPinnedKernel_nearTwoFifths_tiltedBoundaryWeight_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := 2 * openPathLogCubeCutoff (W n)
    Tendsto (fun n ↦ ∫ x, openPathTiltedBoundaryWeight (W n) (T n) t x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 0) := by
  intro W T
  let χ (n : ℕ) := openPathTiltedBoundaryWeight (n := m n) (W n) (T n) t
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hp₀ : Tendsto p atTop (𝓝 0) := hScale
  have hT (n : ℕ) : 0 ≤ T n :=
    mul_nonneg (by norm_num) (zero_le_one.trans (one_le_openPathLogCubeCutoff (hW n)))
  obtain ⟨hJ, hG⟩ := eventually_openKernelBoundaryTilt_tiltedBoundaryWeight_control
    m w hm z hp₀ hB hRadius T hT t
  have hχ (n : ℕ) : Measurable (χ n) := measurable_openPathTiltedBoundaryWeight _ _ _ _
  have hχ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ χ n x := openPathTiltedBoundaryWeight_nonneg _ _ _ _
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  have hPT : Tendsto (fun n ↦ p n * (T n ^ 2 / Real.sqrt (M n))) atTop (𝓝 0) := by
    have h := (tendsto_openPathLogCubeCutoff_pow_div_sqrt hWidth 2).const_mul (4 : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (hp n).le (by positivity)) ?_ h
    filter_upwards [hp₀.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hm : M n ≤ W n := ((div_le_iff₀ (hWp n)).mp hn.le).trans_eq (one_mul _)
    have hMp : 0 < M n := by unfold M; positivity
    have hs := Real.sqrt_pos.mpr (hWp n)
    have h := Real.sqrt_le_sqrt hm
    calc
      _ = Real.sqrt (M n) * T n ^ 2 / W n := by
        change (M n / W n) * (T n ^ 2 / Real.sqrt (M n)) = _
        have he : M n / W n = Real.sqrt (M n) ^ 2 / W n := by rw [Real.sq_sqrt hMp.le]
        rw [he]
        field_simp [(Real.sqrt_pos.mpr hMp).ne', (hWp n).ne']
      _ ≤ Real.sqrt (W n) * T n ^ 2 / W n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (hWp n).le
      _ = _ := by
        change Real.sqrt (W n) * (2 * openPathLogCubeCutoff (W n)) ^ 2 / W n =
          4 * (openPathLogCubeCutoff (W n) ^ 2 / Real.sqrt (W n))
        calc
          _ = Real.sqrt (W n) * (2 * openPathLogCubeCutoff (W n)) ^ 2 / Real.sqrt (W n) ^ 2 := by
            rw [Real.sq_sqrt (hWp n).le]
          _ = _ := by field_simp [hs.ne']; ring
  have hBound : ∀ᶠ n in atTop, ∀ x : Fin (m n + 1) → ℝ, χ n x ≤
      (1 / p n) * (Real.exp (t * scaledOpenPathEndpoint (W n) x) +
        Real.exp (-t * scaledOpenPathEndpoint (W n) x)) := by
    filter_upwards [hPT.eventually (Iio_mem_nhds zero_lt_one)] with n hn x
    have hΦ : openPathBoundaryWeight (T n) x ≤ 1 / p n :=
      (openPathBoundaryWeight_le_div_sqrt_length (hT n) x).trans ((le_div_iff₀ (hp n)).mpr (by
        rw [mul_comm]
        exact hn.le))
    change openPathBoundaryWeight (T n) x * Real.exp (t * scaledOpenPathEndpoint (W n) x) ≤ _
    exact (mul_le_mul_of_nonneg_right hΦ (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity))
  exact (tendsto_integral_scaledOpenPinnedKernel_nearTwoFifths_of_sublinearWidth
    m w hm hw z hScale hB hRadius χ hχ hχ₀ zero_le_one hBound hJ hG).2

end NHBandPoisson
