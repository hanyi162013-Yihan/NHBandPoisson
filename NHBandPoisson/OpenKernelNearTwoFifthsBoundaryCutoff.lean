module

public import NHBandPoisson.OpenKernelNearTwoFifthsCovariantCutoff
public import NHBandPoisson.OpenPathBoundaryWeight

/-! The pointwise covariance translation error is bounded by an
arbitrarily small constant and the averaged boundary weight. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem exists_openKernelNearTwoFifths_boundaryLogExpansion_of_cutoff
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ)
    (T : ℕ → ℝ) (hT₁ : ∀ n, 1 ≤ T n)
    (hr : Tendsto (fun n ↦ T n / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hCubic : Tendsto (fun n ↦ T n ^ 3 / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hSpectral : Tendsto (fun n ↦ T n ^ 2 / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hp₀ : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (_hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
    let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
    let u (n : ℕ) := openKernelVaryingCovariantEndpointStep (m n) (W n) (‖z n‖ ^ 2) t
    let e (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      Real.log (f n (x + u n)) - (Real.log (f n x) - t * scaledOpenPathEndpoint (W n) x) -
        (5 / 4) * (t - t ^ 2) * p n
    ∃ K ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (∀ i, |u n i| ≤ T n) ∧
      ∀ x ∈ openPathIncrementCube (m n) (2 * T n),
        |e n x| ≤ (ε + K * openPathBoundaryWeight (2 * T n) x) * p n ∧ |e n x| ≤ 1 := by
  intro W p f u e
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let r (n : ℕ) := T n / s n
  let D (n : ℕ) := 4 * r n
  let h (n : ℕ) := t / W n
  let δ (n : ℕ) := |‖z n‖ ^ 2 - 2 / 5|
  let Φ (n : ℕ) := openPathBoundaryWeight (n := m n) (2 * T n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hδ₀ (n : ℕ) : 0 ≤ δ n := abs_nonneg _
  have hδB : ∀ᶠ n in atTop, δ n ≤ B / s n := hRadius.mono fun n hn ↦
    (le_div_iff₀ (hs n)).mpr ((mul_comm _ _).le.trans hn)
  have hs₂ (n : ℕ) : s n ^ 2 = W n := Real.sq_sqrt (hWp n).le
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)).const_mul B
    rw [mul_zero] at h
    change Tendsto (fun n ↦ B * (s n)⁻¹) atTop (𝓝 0) at h
    exact squeeze_zero' (Eventually.of_forall hδ₀) (by simpa only [div_eq_mul_inv] using hδB) h
  have hz : Tendsto (fun n ↦ ‖z n‖ ^ 2) atTop (𝓝 (2 / 5)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using hδ
  obtain ⟨A, hA, K, hK, hCmp⟩ := exists_openKernelNearTwoFifths_covariantLogExpansion_bound_of_cutoff m w hm hw T hT₁ hr z hz t
  refine ⟨2 * K * |t|, by positivity, ?_⟩
  intro ε hε
  have hM₁ (n : ℕ) : 1 ≤ M n := by unfold M; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m n))
  have hM (n : ℕ) : 0 < M n := zero_lt_one.trans_le (hM₁ n)
  have hp (n : ℕ) : 0 < p n := div_pos (hM n) (hWp n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hr₀ (n : ℕ) : 0 ≤ r n := (div_pos (hT n) (hs n)).le
  have hD₀ (n : ℕ) : 0 ≤ D n := mul_nonneg (by norm_num) (hr₀ n)
  have hD : Tendsto D atTop (𝓝 0) := by simpa only [mul_zero] using hr.const_mul (4 : ℝ)
  have hD₃ : Tendsto (fun n ↦ W n * D n ^ 3) atTop (𝓝 0) := by
    have h := hCubic.const_mul (64 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change 64 * (T n ^ 3 / s n) = W n * D n ^ 3
    unfold D r
    rw [← hs₂]
    field_simp [(hs n).ne']
    ring
  have hDR : Tendsto (fun n ↦ W n * δ n * D n ^ 2) atTop (𝓝 0) := by
    have h := hSpectral.const_mul (16 * B)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity [hδ₀ n]) ?_ h
    filter_upwards [hδB] with n hn
    calc
      _ ≤ W n * (B / s n) * D n ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (hWp n).le) (sq_nonneg _)
      _ = _ := by
        change W n * (B / s n) * D n ^ 2 = 16 * B * (T n ^ 2 / s n)
        unfold D r
        rw [← hs₂]
        field_simp [(hs n).ne']
        ring
  have hM₃ : Tendsto (fun n ↦ M n * D n ^ 3) atTop (𝓝 0) := by
    have h := hp₀.mul hD₃
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    change (M n / W n) * (W n * D n ^ 3) = _
    field_simp [(hWp n).ne']
  have hMδ : Tendsto (fun n ↦ δ n * M n * D n ^ 2) atTop (𝓝 0) := by
    have h := hp₀.mul hDR
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    change (M n / W n) * (W n * δ n * D n ^ 2) = _
    field_simp [(hWp n).ne']
  have hUniform : Tendsto (fun n ↦ (ε / 2) * p n +
      K * |t| * (D n ^ 2 + M n * D n ^ 3 + δ n * M n * D n ^ 2)) atTop (𝓝 0) := by
    have h := (hp₀.const_mul (ε / 2)).add ((((hD.pow 2).add hM₃).add hMδ).const_mul (K * |t|))
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] using h
  have hInvMW : Tendsto (fun n ↦ (M n * W n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_left (hWp n).le (hM₁ n)) hWidth)
  have hSmall : Tendsto (fun n ↦ K * |t| * (2 * (t * A) ^ 2 / (M n * W n) + W n * D n ^ 3 + W n * δ n * D n ^ 2)) atTop (𝓝 0) := by
    have h := (((hInvMW.const_mul (2 * (t * A) ^ 2)).add hD₃).add hDR).const_mul (K * |t|)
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
  have hδ₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hR₁ 2)
    (mul_nonneg (hδ₀ n) (hM n).le)
  have hBound := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hSq h₃) hδ₂) (show 0 ≤ K * |t| by positivity)
  have he : K * |t| * (2 * (M n * Φ n x / W n) + 2 * ((t * A) ^ 2 / W n ^ 2) + M n * D n ^ 3 + δ n * M n * D n ^ 2) =
      (2 * K * |t| * Φ n x + K * |t| *
        (2 * (t * A) ^ 2 / (M n * W n) + W n * D n ^ 3 + W n * δ n * D n ^ 2)) * p n := by
    change _ = _ * (M n / W n)
    field_simp [(hWp n).ne', (hM n).ne']
    ring
  rw [he] at hBound
  refine ⟨hLoc.trans ((add_le_add le_rfl hBound).trans ?_), hU⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hS.le]) (hp n).le

end NHBandPoisson
