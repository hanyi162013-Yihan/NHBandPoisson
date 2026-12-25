module

public import NHBandPoisson.OpenKernelAngularFlatTranslation
public import NHBandPoisson.OpenPathCovariantRemainderTranslation
public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsNormalizer
public import NHBandPoisson.OpenPathCompensatedEndpointTilt

/-! The covariant log expansion can use a radius depending on the
current increment profile. -/

@[expose] public noncomputable section

open Filter Set
open scoped Matrix BigOperators Topology

namespace NHBandPoisson

theorem exists_openKernelTwoFifths_covariantLogExpansion_bound
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
    let f (n : ℕ) := scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) (W n) (H n)
    let u (n : ℕ) : Fin (m n + 1) → ℝ := (t / Real.sqrt (W n)) • openPathFlatResponse (2 / 5) (m n)
    ∃ A > (0 : ℝ), ∃ K > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      |t / W n| * A ≤ T n / Real.sqrt (W n) ∧ (∀ i, |u n i| ≤ T n) ∧
      ∀ x ∈ openPathIncrementCube (m n) (2 * T n), ∀ D : ℝ,
        0 ≤ D → D ≤ 4 * (T n / Real.sqrt (W n)) →
        (∀ i, |(Real.sqrt (W n))⁻¹ * x i| + |t / W n| * A ≤ D) →
        |Real.log (f n (x + u n)) - (Real.log (f n x) - t * scaledOpenPathEndpoint (W n) x) -
          (5 / 4) * (t - t ^ 2) * p n| ≤
          ε * p n + K * |t| * (D ^ 2 + ((m n + 1 : ℕ) : ℝ) * D ^ 3) := by
  intro W p T H f u
  let q : ℝ := 2 / 5
  let b : ℝ := 5 / 2
  let B := openPathFlatDriftResponseBound q
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let r (n : ℕ) := T n / s n
  let D (n : ℕ) := 4 * r n
  let h (n : ℕ) := t / W n
  let V (n : ℕ) := openPathFlatResponse q (m n)
  let ν (n : ℕ) := (∑ i, V n i) / M n
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have hb : 0 < b := by norm_num [b]
  have hB : 0 ≤ B :=
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _).trans (sum_abs_openPathFlatInverseResponse_sub_bulk_le hq hq' 0)
  have hbEq : (2 * (1 - q) / 3)⁻¹ = b := by norm_num [q, b]
  have hv (n : ℕ) (i : Fin (m n + 1)) : |V n i| ≤ b + B := by
    have h := abs_openPathFlatResponse_le hq hq' i
    rwa [hbEq] at h
  have hV (n : ℕ) : (∑ i, |V n i - b|) ≤ B := by
    have h := sum_abs_openPathFlatInverseResponse_sub_bulk_le hq hq' (m n)
    rwa [hbEq] at h
  obtain ⟨A, hA, K, hK, hRemainder⟩ := exists_openPathCompensatedRemainder_covariantShift_twoFifths
  refine ⟨A, hA, K, hK, ?_⟩
  intro ε hε
  let τ := ε / (8 * (1 + |t| * b))
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨ρ, hρ, _, C, hC, W₀, hPref⟩ :=
    openKernelClippedLogPrefactor_flatTranslation (1 / 2) τ (by norm_num) (by norm_num) hτ
  let A' := max A (b + B)
  have hA' : 0 < A' := hA.trans_le (le_max_left _ _)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hMp (n : ℕ) : 0 < M n := by unfold M; positivity
  have hp (n : ℕ) : 0 < p n := div_pos (hMp n) (hWp n)
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (m n) 1) hm)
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
  have hDL : Tendsto D atTop (𝓝 0) := by
    simpa only [mul_zero] using hrL.const_mul (4 : ℝ)
  have hStep : ∀ᶠ n in atTop, |h n| * A' ≤ r n := by
    have h6 : Tendsto (fun n ↦ T n ^ 6) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (6 : ℕ) ≠ 0)) hTL
    have hE := h6.eventually_ge_atTop (|t| * A')
    filter_upwards [hE] with n hn
    unfold h
    rw [abs_div, abs_of_pos (hWp n), div_mul_eq_mul_div]
    apply (div_le_iff₀ (hWp n)).mpr
    rw [hrEq, ← hT₁₀]
    exact hn.trans_eq (by field_simp [(hT n).ne'])
  have hν : Tendsto ν atTop (𝓝 b) := by
    have h := tendsto_openPathFlatEndpointVariance_div_length hq hq' m hm
    rw [show 3 / (2 * (1 - q)) = b by norm_num [q, b]] at h
    refine h.congr fun n ↦ ?_
    rw [coe_openPathFlatEndpointVariance hq hq' (by norm_num : 0 ≤ (1 : ℝ)) (m n), inv_one, one_mul]
    rfl
  have hVar : Tendsto (fun n ↦ (t ^ 2 / 2) * |ν n - b|) atTop (𝓝 0) := by
    have h := (hν.sub_const b)
    rw [sub_self] at h
    simpa only [abs_zero, mul_zero, Function.comp_def] using ((continuous_abs.tendsto 0).comp h).const_mul (t ^ 2 / 2)
  have hEnd : Tendsto (fun n ↦ |t| * (C * b + 76516 * B) / M n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hM).const_mul (|t| * (C * b + 76516 * B))
  have hτb : τ * (|t| * b) ≤ ε / 8 := by
    have h : |t| * b / (1 + |t| * b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    unfold τ
    rw [show ε / (8 * (1 + |t| * b)) * (|t| * b) =
      (ε / 8) * (|t| * b / (1 + |t| * b)) by
        field_simp [show 1 + |t| * b ≠ 0 by positivity]]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)
  filter_upwards [hStep, hDL.eventually (Iio_mem_nhds (show 0 < min (1 : ℝ) ρ by positivity)),
    hw.eventually_ge_atTop (max 100 W₀),
    hVar.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity)),
    hEnd.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity))]
    with n hn hDn hwn hVar' hEnd'
  have hwn₁ : 100 ≤ w n := (le_max_left _ _).trans hwn
  have hwn₂ : W₀ ≤ w n := (le_max_right _ _).trans hwn
  have hD₁ : D n ≤ 1 := hDn.le.trans (min_le_left _ _)
  have hDρ : D n ≤ ρ := hDn.le.trans (min_le_right _ _)
  have hhA : |h n| * A ≤ r n := (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)).trans hn
  have hhb : |h n * b| ≤ r n := by
    rw [abs_mul, abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hB).trans (le_max_right _ _)) (abs_nonneg _)).trans hn
  have hStep' (i : Fin (m n + 1)) : |u n i| ≤ T n := by
    change |(t / s n) * V n i| ≤ T n
    rw [abs_mul, abs_div, abs_of_pos (hs n)]
    apply (le_div_iff₀ (hs n)).mp at hn
    have h' : |t| / s n * A' ≤ T n := by
      have h := hn
      change |t / W n| * A' * s n ≤ T n at h
      rw [abs_div, abs_of_pos (hWp n), ← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le] at h
      have he : |t| / (s n ^ 2) * A' * s n = |t| / s n * A' := by field_simp [(hs n).ne']
      rwa [he] at h
    exact (mul_le_mul_of_nonneg_left ((hv n i).trans (le_max_right _ _)) (by positivity)).trans h'
  refine ⟨hhA, hStep', ?_⟩
  intro x hx R hR₀ hRD hRcube
  let y (i : Fin (m n + 1)) := (s n)⁻¹ * x i
  let y' := y + h n • V n
  let y₀ (i : Fin (m n + 1)) := y i + h n * b
  let E := openPathCompensatedRemainder (n := m n) q q
  let Q (v : Fin (m n + 1) → ℝ) := (v ⬝ᵥ (openPathFlatPrecision q (m n) *ᵥ v)) / 2
  have hy (i : Fin (m n + 1)) : |y i| ≤ 2 * r n := by
    unfold y r
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hs n))]
    exact (mul_le_mul_of_nonneg_left (mem_openPathIncrementCube.mp hx i) (inv_nonneg.mpr (hs n).le)).trans_eq (by ring)
  have hLog (x' : Fin (m n + 1) → ℝ) :
      Real.log (f n x') =
      -W n * openPathCompensatedEnergy q q (fun i ↦ (s n)⁻¹ * x' i) +
        (H n (fun i ↦ (s n)⁻¹ * x' i) - H n 0) := Real.log_exp _
  have hy' : (fun i ↦ (s n)⁻¹ * (x + u n) i) = y' := by
    funext i
    change (s n)⁻¹ * (x i + (t / s n) * V n i) = (s n)⁻¹ * x i + h n * V n i
    unfold h
    rw [← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
    field_simp [(hs n).ne']
  have hQ := openPathFlatQuadratic_covariantShift_eq hq hq' y (h n)
  change Q y' - Q y = h n * (∑ i, y i) + h n ^ 2 / 2 * ∑ i, V n i at hQ
  have hE : |E y' - E y| ≤ K * (R ^ 2 + M n * R ^ 3) * |h n| :=
    hRemainder y (h n) R hR₀ (hRD.trans hD₁) hRcube
  have hCorr₁ : (∑ i, |y' i - y₀ i|) ≤ |h n| * B := by
    have he (i : Fin (m n + 1)) : y' i - y₀ i = h n * (V n i - b) := by
      change (y i + h n * V n i) - (y i + h n * b) = _
      ring
    simp_rw [he, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hV n) (abs_nonneg _)
  have hCorr : |H n y' - H n y₀| ≤ 76516 * (|h n| * B) :=
    (abs_openKernelWideClippedLogPrefactor_sub_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left hCorr₁ (by norm_num))
  have huz : ‖z n‖ ^ 2 ≤ 1 - 1 / 2 := by rw [hz n]; norm_num
  have hρ₀ : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨neg_nonpos.mpr hρ.le, hρ.le⟩
  have hyρ : ∀ i, |y i| ≤ ρ := fun i ↦ (hy i).trans ((show 2 * r n ≤ D n by
    unfold D; linarith only [(hR n).le]).trans hDρ)
  have hρ₁ : h n * b ∈ Icc (-ρ) ρ := abs_le.mp (hhb.trans ((show r n ≤ D n by
    unfold D; linarith only [(hR n).le]).trans hDρ))
  have hHF := hPref (w n) hwn₂ (z n) huz (m n) y hyρ 0 hρ₀ (h n * b) hρ₁
  simp only [add_zero, sub_zero, abs_mul, abs_of_pos hb] at hHF
  have hH₁ : |H n y₀ - H n y - (M n / 2) * (h n * b)| ≤
      (τ * M n + C) * (|h n| * b) := by
    unfold H openKernelWideClippedLogPrefactor
    simpa only [ite_eq_left hwn₁, y₀, M] using hHF
  have hH : |H n y' - H n y - (M n / 2) * (h n * b)| ≤
      (τ * (|t| * b) + |t| * (C * b + 76516 * B) / M n) * p n := by
    have he : H n y' - H n y - (M n / 2) * (h n * b) =
        (H n y' - H n y₀) + (H n y₀ - H n y - (M n / 2) * (h n * b)) := by ring
    rw [he]
    refine ((abs_add_le _ _).trans (add_le_add hCorr hH₁)).trans_eq ?_
    unfold h p
    rw [abs_div, abs_of_pos (hWp n)]
    change _ = _ * (M n / W n)
    field_simp [(hMp n).ne', (hWp n).ne']
    ring
  rw [hLog (x + u n), hLog x, hy']
  have hMain : -W n * openPathCompensatedEnergy q q y' + (H n y' - H n 0) -
       (-W n * openPathCompensatedEnergy q q y + (H n y - H n 0) - t * scaledOpenPathEndpoint (W n) x) -
       (5 / 4) * (t - t ^ 2) * p n =
       -W n * (E y' - E y) + (H n y' - H n y - (M n / 2) * (h n * b)) -
         (t ^ 2 / 2) * (ν n - b) * p n := by
    have hE' (y : Fin (m n + 1) → ℝ) : openPathCompensatedEnergy q q y = E y + Q y := by
      unfold E Q openPathCompensatedRemainder
      ring
    rw [hE', hE']
    have hQ' : Q y' = Q y + (h n * (∑ i, y i) + h n ^ 2 / 2 * ∑ i, V n i) :=
      sub_eq_iff_eq_add'.mp hQ
    rw [hQ']
    have hS : (∑ i, y i) = scaledOpenPathEndpoint (W n) x := by unfold y scaledOpenPathEndpoint s; rw [Finset.mul_sum]
    rw [hS]
    unfold h p b ν
    change _ = _ - (t ^ 2 / 2) * ((∑ i, V n i) / M n - 5 / 2) * (M n / W n)
    field_simp [(hWp n).ne', (hMp n).ne']
    ring
  rw [hMain]
  have hEB : |-W n * (E y' - E y)| ≤ K * |t| * (R ^ 2 + M n * R ^ 3) := by
    rw [abs_mul, abs_neg, abs_of_pos (hWp n)]
    refine (mul_le_mul_of_nonneg_left hE (hWp n).le).trans_eq ?_
    unfold h
    rw [abs_div, abs_of_pos (hWp n)]
    field_simp [(hWp n).ne']
  have hVBound : |(t ^ 2 / 2) * (ν n - b) * p n| ≤ ((t ^ 2 / 2) * |ν n - b|) * p n := by
    rw [abs_mul, abs_mul, abs_of_pos (hp n), abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
  have hHV : (τ * (|t| * b) + |t| * (C * b + 76516 * B) / M n) * p n +
      ((t ^ 2 / 2) * |ν n - b|) * p n ≤ ε * p n := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hp n).le
    exact (add_le_add (add_le_add hτb hEnd'.le) hVar'.le).trans (by linarith only [hε])
  have hAll := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hEB hH)) hVBound)
  refine hAll.trans ?_
  rw [add_assoc]
  exact (add_le_add le_rfl hHV).trans_eq (add_comm _ _)

end NHBandPoisson
