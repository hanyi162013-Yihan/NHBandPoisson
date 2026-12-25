module

public import NHBandPoisson.OpenKernelTwoFifthsPointwiseCovariantLogExpansion

/-! The covariant translation turns the tilted kernel density into
the original one with an explicit first-order log-mass correction. -/

@[expose] public noncomputable section

open Filter Set
open scoped Matrix BigOperators Topology

namespace NHBandPoisson

def openKernelCovariantEndpointStep (n : ℕ) (W t : ℝ) : Fin (n + 1) → ℝ :=
  (t / Real.sqrt W) • openPathFlatResponse (2 / 5) n

theorem eventually_abs_openKernelTwoFifths_covariantLogExpansion
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hLower : Tendsto (fun n ↦ (((w n + 2 : ℕ) : ℝ) ^ (1 / 5 : ℝ)) / ((m n + 1 : ℕ) : ℝ))
      atTop (𝓝 0)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
    let f (n : ℕ) := scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) (W n) (H n)
    let u (n : ℕ) := openKernelCovariantEndpointStep (m n) (W n) t
    ∀ᶠ n in atTop, (∀ i, |u n i| ≤ T n) ∧ ∀ x ∈ openPathIncrementCube (m n) (2 * T n),
      |Real.log (f n (x + u n)) - (Real.log (f n x) - t * scaledOpenPathEndpoint (W n) x) -
        (5 / 4) * (t - t ^ 2) * p n| ≤ ε * p n := by
  intro W p T H f u
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let r (n : ℕ) := T n / s n
  let D (n : ℕ) := 4 * r n
  let h (n : ℕ) := t / W n
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hMp (n : ℕ) : 0 < M n := by unfold M; positivity
  have hp (n : ℕ) : 0 < p n := div_pos (hMp n) (hWp n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hTL : Tendsto T atTop atTop := tendsto_openPathTenthRootCutoff hWidth
  have hT₅ (n : ℕ) : T n ^ 5 = s n := openPathTenthRootCutoff_pow_five (hWp n).le
  have hT₁₀ (n : ℕ) : T n ^ 10 = W n := openPathTenthRootCutoff_pow_ten (hWp n).le
  have hR (n : ℕ) : 0 < r n := div_pos (hT n) (hs n)
  have hrEq (n : ℕ) : r n = (T n ^ 4)⁻¹ := by
    unfold r
    rw [← hT₅]
    field_simp [(hT n).ne']
  have hrL : Tendsto r atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (4 : ℕ) ≠ 0)) hTL)).congr ?_
    exact fun n ↦ (hrEq n).symm
  obtain ⟨A, hA, K, hK, hCmp⟩ := exists_openKernelTwoFifths_covariantLogExpansion_bound m w hm hw z hz t
  have hBound : Tendsto (fun n ↦ K * |t| * (W n * D n ^ 2 / M n + W n * D n ^ 3)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ W n * D n ^ 2 / M n) atTop (𝓝 0) := by
      have h := hLower.const_mul (16 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      change 16 * (W n ^ (1 / 5 : ℝ) / M n) = _
      rw [← show T n ^ 2 = W n ^ (1 / 5 : ℝ) by
        rw [openPathTenthRootCutoff_pow (hWp n).le]; norm_num]
      unfold D
      rw [hrEq, ← hT₁₀]
      field_simp [(hT n).ne', (hMp n).ne']
      ring
    have h₂ : Tendsto (fun n ↦ W n * D n ^ 3) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
        (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (2 : ℕ) ≠ 0)) hTL)).const_mul (64 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      change 64 * (T n ^ 2)⁻¹ = _
      unfold D
      rw [hrEq, ← hT₁₀]
      field_simp [(hT n).ne']
      ring
    simpa only [add_zero, mul_zero] using (h₁.add h₂).const_mul (K * |t|)
  filter_upwards [hCmp (ε / 2) (half_pos hε), hBound.eventually (Iio_mem_nhds (half_pos hε))]
    with n hn hErr
  refine ⟨hn.2.1, ?_⟩
  intro x hx
  have hCube (i : Fin (m n + 1)) : |(s n)⁻¹ * x i| + |h n| * A ≤ D n := by
    have hy : |(s n)⁻¹ * x i| ≤ 2 * r n := by
      unfold r
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hs n))]
      exact (mul_le_mul_of_nonneg_left (mem_openPathIncrementCube.mp hx i)
        (inv_nonneg.mpr (hs n).le)).trans_eq (by ring)
    have hStep : |h n| * A ≤ r n := hn.1
    unfold D
    linarith only [hy, hStep, (hR n).le]
  have hLoc := hn.2.2 x hx (D n) (by unfold D; positivity [(hR n).le]) le_rfl hCube
  refine hLoc.trans ?_
  have hScaleEq : K * |t| * (D n ^ 2 + M n * D n ^ 3) =
      (K * |t| * (W n * D n ^ 2 / M n + W n * D n ^ 3)) * p n := by
    change _ = _ * (M n / W n)
    field_simp [(hWp n).ne', (hMp n).ne']
  rw [hScaleEq, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hErr.le]) (hp n).le

end NHBandPoisson
