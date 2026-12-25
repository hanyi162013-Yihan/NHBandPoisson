module

public import NHBandPoisson.OpenKernelTwoFifthsPointwiseCovariantLogExpansion
public import NHBandPoisson.OpenKernelTwoFifthsCovariantLogExpansion
public import NHBandPoisson.OpenPathBoundaryWeight

/-! The pointwise covariance translation error is bounded by an
arbitrarily small constant and the averaged boundary weight. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem exists_openKernelTwoFifths_boundaryLogExpansion
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
    let f (n : ℕ) := scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) (W n) (H n)
    let u (n : ℕ) := openKernelCovariantEndpointStep (m n) (W n) t
    let e (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      Real.log (f n (x + u n)) - (Real.log (f n x) - t * scaledOpenPathEndpoint (W n) x) -
        (5 / 4) * (t - t ^ 2) * p n
    ∃ B ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (∀ i, |u n i| ≤ T n) ∧
      ∀ x ∈ openPathIncrementCube (m n) (2 * T n),
        |e n x| ≤ (ε + B * openPathBoundaryWeight (2 * T n) x) * p n ∧ |e n x| ≤ 1 := by
  intro W p T H f u e
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let r (n : ℕ) := T n / s n
  let D (n : ℕ) := 4 * r n
  let h (n : ℕ) := t / W n
  let Φ (n : ℕ) := openPathBoundaryWeight (n := m n) (2 * T n)
  obtain ⟨A, hA, K, hK, hCmp⟩ := exists_openKernelTwoFifths_covariantLogExpansion_bound m w hm hw z hz t
  refine ⟨2 * K * |t|, by positivity, ?_⟩
  intro ε hε
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hs₂ (n : ℕ) : s n ^ 2 = W n := Real.sq_sqrt (hWp n).le
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hM₁ (n : ℕ) : 1 ≤ M n := by unfold M; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m n))
  have hM (n : ℕ) : 0 < M n := zero_lt_one.trans_le (hM₁ n)
  have hp (n : ℕ) : 0 < p n := div_pos (hM n) (hWp n)
  have hp₀ := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hTL : Tendsto T atTop atTop := tendsto_openPathTenthRootCutoff hWidth
  have hT₅ (n : ℕ) : T n ^ 5 = s n := openPathTenthRootCutoff_pow_five (hWp n).le
  have hT₁₀ (n : ℕ) : T n ^ 10 = W n := openPathTenthRootCutoff_pow_ten (hWp n).le
  have hr₀ (n : ℕ) : 0 ≤ r n := (div_pos (hT n) (hs n)).le
  have hD₀ (n : ℕ) : 0 ≤ D n := mul_nonneg (by norm_num) (hr₀ n)
  have hrEq (n : ℕ) : r n = (T n ^ 4)⁻¹ := by
    unfold r
    rw [← hT₅]
    field_simp [(hT n).ne']
  have hr : Tendsto r atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (4 : ℕ) ≠ 0)) hTL)).congr ?_
    exact fun n ↦ (hrEq n).symm
  have hD : Tendsto D atTop (𝓝 0) := by simpa only [mul_zero] using hr.const_mul (4 : ℝ)
  have hD₃ : Tendsto (fun n ↦ W n * D n ^ 3) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (2 : ℕ) ≠ 0)) hTL)).const_mul (64 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change 64 * (T n ^ 2)⁻¹ = _
    unfold D
    rw [hrEq, ← hT₁₀]
    field_simp [(hT n).ne']
    ring
  have hM₃ : Tendsto (fun n ↦ M n * D n ^ 3) atTop (𝓝 0) := by
    have h := hp₀.mul hD₃
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    change (M n / W n) * (W n * D n ^ 3) = _
    field_simp [(hWp n).ne']
  have hUniform : Tendsto (fun n ↦ (ε / 2) * p n + K * |t| * (D n ^ 2 + M n * D n ^ 3)) atTop (𝓝 0) := by
    have h := (hp₀.const_mul (ε / 2)).add (((hD.pow 2).add hM₃).const_mul (K * |t|))
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] using h
  have hInvMW : Tendsto (fun n ↦ (M n * W n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_left (hWp n).le (hM₁ n)) hWidth)
  have hSmall : Tendsto (fun n ↦ K * |t| * (2 * (t * A) ^ 2 / (M n * W n) + W n * D n ^ 3)) atTop (𝓝 0) := by
    have h := ((hInvMW.const_mul (2 * (t * A) ^ 2)).add hD₃).const_mul (K * |t|)
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using h
  filter_upwards [hCmp (ε / 2) (half_pos hε),
    hUniform.eventually (Iio_mem_nhds zero_lt_one),
    hSmall.eventually (Iio_mem_nhds (half_pos hε))] with n hn hUnif hS
  refine ⟨hn.2.1, ?_⟩
  intro x hx
  have hY (i : Fin (m n + 1)) : |(s n)⁻¹ * x i| ≤ 2 * r n := by
    unfold r
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hs n))]
    exact (mul_le_mul_of_nonneg_left (mem_openPathIncrementCube.mp hx i) (inv_nonneg.mpr (hs n).le)).trans_eq
      (by ring)
  have hStep : |h n| * A ≤ r n := hn.1
  have hUniformCube (i : Fin (m n + 1)) : |(s n)⁻¹ * x i| + |h n| * A ≤ D n :=
    (add_le_add (hY i) hStep).trans (by unfold D; linarith only [hr₀ n])
  have hU : |e n x| ≤ 1 :=
    (hn.2.2 x hx (D n) (hD₀ n) le_rfl hUniformCube).trans hUnif.le
  let L := Real.sqrt (M n * Φ n x) / s n
  let R := min (D n) (L + |h n| * A)
  have hL : 0 ≤ L := div_nonneg (Real.sqrt_nonneg _) (hs n).le
  have hR : 0 ≤ R := le_min (hD₀ n) (add_nonneg hL (mul_nonneg (abs_nonneg _) hA.le))
  have hR₁ : R ≤ D n := min_le_left _ _
  have hR₂ : R ≤ L + |h n| * A := min_le_right _ _
  have hCube (i : Fin (m n + 1)) : |(s n)⁻¹ * x i| + |h n| * A ≤ R := by
    apply le_min (hUniformCube i)
    refine add_le_add ?_ le_rfl
    have hsQ := sq_openPathIncrement_le_boundaryWeight hx i
    change |x i| ^ 2 ≤ M n * Φ n x at hsQ
    have hsB := Real.sqrt_le_sqrt hsQ
    rw [Real.sqrt_sq (abs_nonneg _)] at hsB
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hs n))]
    exact (mul_le_mul_of_nonneg_left hsB (inv_nonneg.mpr (hs n).le)).trans_eq (by unfold L; ring)
  have hLoc := hn.2.2 x hx R hR hR₁ hCube
  have hSq : R ^ 2 ≤ 2 * (M n * Φ n x / W n) + 2 * ((t * A) ^ 2 / (W n) ^ 2) := by
    have hPow := pow_le_pow_left₀ hR hR₂ 2
    have hLSq : L ^ 2 = (M n * Φ n x) / W n := by
      unfold L
      rw [div_pow, Real.sq_sqrt (mul_nonneg (hM n).le (openPathBoundaryWeight_nonneg _ _)), hs₂]
    have hTSq : (|h n| * A) ^ 2 = (t * A) ^ 2 / W n ^ 2 := by
      unfold h
      rw [mul_pow, sq_abs, div_pow, mul_pow]
      ring
    exact hPow.trans (by
      calc
        _ ≤ 2 * L ^ 2 + 2 * (|h n| * A) ^ 2 := by nlinarith only [sq_nonneg (L - |h n| * A)]
        _ = _ := by rw [hLSq, hTSq])
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hR₁ 3) (hM n).le
  have hBound := mul_le_mul_of_nonneg_left (add_le_add hSq h₃) (show 0 ≤ K * |t| by positivity)
  have he : K * |t| * (2 * (M n * Φ n x / W n) + 2 * ((t * A) ^ 2 / W n ^ 2) + M n * D n ^ 3) =
      (2 * K * |t| * Φ n x + K * |t| * (2 * (t * A) ^ 2 / (M n * W n) + W n * D n ^ 3)) * p n := by
    change _ = _ * (M n / W n)
    field_simp [(hWp n).ne', (hM n).ne']
    ring
  rw [he] at hBound
  refine ⟨hLoc.trans ((add_le_add le_rfl hBound).trans ?_), hU⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hS.le]) (hp n).le

end NHBandPoisson
