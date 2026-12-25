module

public import NHBandPoisson.OpenKernelHomogeneousAngularTranslation
public import NHBandPoisson.OpenPathFlatResponseSymmetry
public import NHBandPoisson.OpenPathVaryingCovariantRemainder
public import NHBandPoisson.OpenPathCompensatedEndpointTilt

/-! Translating along the inverse precision response at the current
radius gives the local signed endpoint expansion. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openKernelVaryingCovariantEndpointStep (m : ℕ) (W q t : ℝ) : Fin (m + 1) → ℝ :=
  (t / Real.sqrt W) • openPathFlatResponse q m

theorem exists_openKernelNearTwoFifths_covariantLogExpansion_bound_of_cutoff
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (T : ℕ → ℝ) (hT₁ : ∀ n, 1 ≤ T n)
    (hrL : Tendsto (fun n ↦ T n / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : Tendsto (fun n ↦ ‖z n‖ ^ 2) atTop (𝓝 (2 / 5))) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let q (n : ℕ) := ‖z n‖ ^ 2
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
    let u (n : ℕ) := openKernelVaryingCovariantEndpointStep (m n) (W n) (q n) t
    ∃ A > (0 : ℝ), ∃ K > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      |t / W n| * A ≤ T n / Real.sqrt (W n) ∧ (∀ i, |u n i| ≤ T n) ∧
      ∀ x ∈ openPathIncrementCube (m n) (2 * T n), ∀ D : ℝ,
        0 ≤ D → D ≤ 4 * (T n / Real.sqrt (W n)) →
        (∀ i, |(Real.sqrt (W n))⁻¹ * x i| + |t / W n| * A ≤ D) →
        |Real.log (f n (x + u n)) - (Real.log (f n x) - t * scaledOpenPathEndpoint (W n) x) -
          (5 / 4) * (t - t ^ 2) * p n| ≤
          ε * p n + K * |t| * (D ^ 2 + ((m n + 1 : ℕ) : ℝ) * D ^ 3 +
            |q n - 2 / 5| * ((m n + 1 : ℕ) : ℝ) * D ^ 2) := by
  intro W q p f u
  let b (n : ℕ) := (2 * (1 - q n) / 3)⁻¹
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let r (n : ℕ) := T n / s n
  let h (n : ℕ) := t / W n
  let V (n : ℕ) := openPathFlatResponse (q n) (m n)
  let ν (n : ℕ) := (∑ i, V n i) / M n
  let ℓ := (5 / 4) * (t - t ^ 2)
  have hNear : ∀ᶠ n in atTop, q n ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ q n ≤ 21 / 50 := by
    filter_upwards [hz.eventually (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 2 / 5)
      (by norm_num : (2 / 5 : ℝ) < 21 / 50))] with n hn
    exact ⟨⟨hn.1.le, hn.2.le.trans (by norm_num)⟩, hn.2.le⟩
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hM₀ (n : ℕ) : 0 < M n := by unfold M; positivity
  have hp (n : ℕ) : 0 < p n := div_pos (hM₀ n) (hWp n)
  have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (m n) 1) hm)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hTp (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hr (n : ℕ) : 0 < r n := div_pos (hTp n) (hs n)
  obtain ⟨B, hB, hBoundary⟩ := exists_openPathFlatResponse_uniform_boundary_bound
  obtain ⟨A, hA, K, hK, hRemainder⟩ := exists_openPathCompensatedRemainder_varying_covariantShift
  let A' := max A (3 + B)
  have hA' : 0 < A' := hA.trans_le (le_max_left _ _)
  have hb : Tendsto b atTop (𝓝 (5 / 2)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).const_mul (2 : ℝ) |>.div_const 3
    have h' := h.inv₀ (by norm_num)
    norm_num at h' ⊢
    exact h'.congr fun n ↦ by unfold b q; rw [inv_div]
  have hν : Tendsto ν atTop (𝓝 (5 / 2)) := by
    have hD : Tendsto (fun n ↦ ν n - b n) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      have h := (tendsto_inv_atTop_zero.comp hM).const_mul B
      rw [mul_zero] at h
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ h
      filter_upwards [hNear] with n hn
      change |ν n - b n| ≤ B * (M n)⁻¹
      have he : ν n - b n = (∑ i, (V n i - b n)) / M n := by
        unfold ν
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold M
        field_simp [(show (0 : ℝ) < (m n + 1 : ℕ) by positivity).ne']
      rw [he, abs_div, abs_of_pos (hM₀ n), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (hBoundary (q n) hn.1 (m n))) (hM₀ n).le
    simpa only [zero_add, sub_add_cancel] using hD.add hb
  have hCoeff : Tendsto (fun n ↦ t / 2 * b n - t ^ 2 / 2 * ν n) atTop (𝓝 ℓ) := by
    have he : t / 2 * (5 / 2 : ℝ) - t ^ 2 / 2 * (5 / 2 : ℝ) = ℓ := by unfold ℓ; ring
    exact he ▸ (hb.const_mul (t / 2)).sub (hν.const_mul (t ^ 2 / 2))
  have hStep : ∀ᶠ n in atTop, |h n| * A' ≤ r n := by
    have hL : Tendsto (fun n ↦ s n * T n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_right (hs n).le (hT₁ n))
        (Real.tendsto_sqrt_atTop.comp hWidth)
    filter_upwards [hL.eventually_ge_atTop (|t| * A')] with n hn
    unfold h
    rw [abs_div, abs_of_pos (hWp n), div_mul_eq_mul_div]
    apply (div_le_iff₀ (hWp n)).mpr
    exact hn.trans_eq (by
      unfold r
      rw [← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
      field_simp [(hs n).ne'])
  refine ⟨A', hA', K, hK, ?_⟩
  intro ε hε
  let τ := ε / (12 * (1 + |t|))
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : 3 * τ * |t| ≤ ε / 4 := by
    have h := (div_le_one (by positivity : 0 < 1 + |t|)).mpr (show |t| ≤ 1 + |t| by linarith)
    calc
      _ = (ε / 4) * (|t| / (1 + |t|)) := by
        unfold τ
        field_simp [show (1 + |t|) ≠ 0 by positivity]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)
  obtain ⟨ρ, hρ, hρ₁, C, hC, W₀, hPref⟩ := openKernelHomogeneousLogPrefactor_flatTranslation τ hτ
  have hRLimit : Tendsto (fun n ↦ 4 * r n) atTop (𝓝 0) := by simpa only [mul_zero] using hrL.const_mul 4
  have hErr := (tendsto_inv_atTop_zero.comp hM).const_mul (|t| * (3 * C + 255016 * B))
  rw [mul_zero] at hErr
  have hCD := hCoeff.sub_const ℓ
  rw [sub_self] at hCD
  have hAbs : Tendsto (fun n ↦ |t / 2 * b n - t ^ 2 / 2 * ν n - ℓ|) atTop (𝓝 0) := by
    simpa only [abs_zero, Function.comp_def] using (continuous_abs.tendsto 0).comp hCD
  filter_upwards [hNear, hStep, hRLimit.eventually (Iio_mem_nhds hρ),
    hw.eventually_ge_atTop (max 100 W₀),
    hErr.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4)),
    hAbs.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))]
    with n hqn hSn hρn hwn hEn hCn
  have hq₀ : 0 ≤ q n := sq_nonneg _
  have hq₁ : q n < 1 := hqn.1.2.trans_lt (by norm_num)
  have hb₀ : 0 < b n := inv_pos.mpr (div_pos (mul_pos (by norm_num) (sub_pos.mpr hq₁)) (by norm_num))
  have hb₃ : b n ≤ 3 := by
    unfold b
    rw [← one_div, div_le_iff₀ (div_pos (mul_pos (by norm_num) (sub_pos.mpr hq₁)) (by norm_num))]
    linarith only [hqn.1.2]
  have hV (i : Fin (m n + 1)) : |V n i| ≤ A' := by
    have h := (Finset.single_le_sum (fun j _ ↦ abs_nonneg (V n j - b n)) (Finset.mem_univ i)).trans
      (hBoundary (q n) hqn.1 (m n))
    calc
      _ = |(V n i - b n) + b n| := by rw [sub_add_cancel]
      _ ≤ B + 3 := (abs_add_le _ _).trans (by rw [abs_of_pos hb₀]; exact add_le_add h hb₃)
      _ ≤ _ := by rw [add_comm]; exact le_max_right _ _
  have hρ' : 4 * r n ≤ ρ := hρn.le
  have hBstep : |h n * b n| ≤ r n := by
    rw [abs_mul, abs_of_pos hb₀]
    exact (mul_le_mul_of_nonneg_left ((hb₃.trans (le_add_of_nonneg_right hB.le)).trans
      (le_max_right _ _)) (abs_nonneg _)).trans hSn
  have hU (i : Fin (m n + 1)) : |u n i| ≤ T n := by
    have he : |u n i| = |h n| * |V n i| * s n := by
      change |(t / s n) * V n i| = _
      unfold h
      rw [abs_mul, abs_div, abs_of_pos (hs n), abs_div, abs_of_pos (hWp n),
        ← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
      field_simp [(hs n).ne']
    rw [he]
    have he' : r n * s n = T n := by unfold r; field_simp [(hs n).ne']
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hV i) (abs_nonneg _)).trans hSn)
      (hs n).le).trans_eq he'
  refine ⟨hSn, hU, ?_⟩
  intro x hx D hD hDR hDx
  let y (i : Fin (m n + 1)) := (s n)⁻¹ * x i
  let y' := y + h n • V n
  let y₀ (i : Fin (m n + 1)) := y i + h n * b n
  let H := openKernelHomogeneousLogPrefactor (n := m n) (w n) (z n)
  let E := openPathCompensatedRemainder (n := m n) (q n) (q n)
  let Q (x : Fin (m n + 1) → ℝ) := x ⬝ᵥ (openPathFlatPrecision (q n) (m n) *ᵥ x) / 2
  have hDρ : D ≤ ρ := hDR.trans hρ'
  have hD₁ : D ≤ 1 := hDρ.trans (hρ₁.trans (by norm_num))
  have hy (i : Fin (m n + 1)) : |y i| ≤ 2 * r n := by
    unfold y r
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hs n))]
    exact (mul_le_mul_of_nonneg_left (mem_openPathIncrementCube.mp hx i) (inv_nonneg.mpr (hs n).le)).trans_eq (by ring)
  have hyρ (i : Fin (m n + 1)) : |y i| ≤ ρ :=
    (hy i).trans ((by linarith only [(hr n).le] : 2 * r n ≤ 4 * r n).trans hρ')
  have hy'₁ (i : Fin (m n + 1)) : |y' i| ≤ 1 := by
    change |y i + h n * V n i| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (h n) (V n i)]
    exact ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV i) (abs_nonneg _))).trans (hDx i)).trans hD₁
  have hy₀₁ (i : Fin (m n + 1)) : |y₀ i| ≤ 1 :=
    (abs_add_le _ _).trans (((add_le_add (hy i) hBstep).trans
      (by linarith only [(hr n).le] : 2 * r n + r n ≤ 4 * r n)).trans (hρ'.trans (hρ₁.trans (by norm_num))))
  have hu₀ : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨neg_nonpos.mpr hρ.le, hρ.le⟩
  have huρ : h n * b n ∈ Icc (-ρ) ρ := abs_le.mp
    (hBstep.trans ((by linarith only [(hr n).le] : r n ≤ 4 * r n).trans hρ'))
  have hPref₀ := hPref (w n) ((le_max_right _ _).trans hwn) (z n) hqn.2 (m n) y hyρ 0 hu₀ _ huρ
  have hBnd : (∑ i, |y' i - y₀ i|) ≤ |h n| * B := by
    have he (i : Fin (m n + 1)) : y' i - y₀ i = h n * (V n i - b n) := by
      change y i + h n * V n i - (y i + h n * b n) = _
      ring
    simp_rw [he, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hBoundary (q n) hqn.1 (m n)) (abs_nonneg _)
  have hPref₁ := (abs_openKernelHomogeneousLogPrefactor_sub_le ((le_max_left _ _).trans hwn)
    (z n) hqn.2 y' y₀ hy'₁ hy₀₁).trans (mul_le_mul_of_nonneg_left hBnd (by norm_num))
  have hPref₂ : |H y₀ - H y - (M n / 2) * (h n * b n)| ≤ (τ * M n + C) * (|h n| * 3) := by
    simp only [add_zero, sub_zero, abs_mul, abs_of_pos hb₀] at hPref₀
    exact hPref₀.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb₃ (abs_nonneg _))
      (by positivity [(hM₀ n).le, hC]))
  have hPref₃ : |H y' - H y - (M n / 2) * (h n * b n)| ≤ (ε / 2) * p n := by
    rw [show H y' - H y - (M n / 2) * (h n * b n) =
      (H y' - H y₀) + (H y₀ - H y - (M n / 2) * (h n * b n)) by ring]
    refine ((abs_add_le _ _).trans (add_le_add hPref₁ hPref₂)).trans ?_
    have he : 255016 * (|h n| * B) + (τ * M n + C) * (|h n| * 3) =
        (3 * τ * |t| + |t| * (3 * C + 255016 * B) / M n) * p n := by
      unfold h p
      rw [abs_div, abs_of_pos (hWp n)]
      change _ = _ * (M n / W n)
      field_simp [(hM₀ n).ne', (hWp n).ne']
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (by
      change |t| * (3 * C + 255016 * B) * (M n)⁻¹ < ε / 4 at hEn
      rw [← div_eq_mul_inv] at hEn
      linarith only [hτ', hEn]) (hp n).le
  have hER := hRemainder (q n) hqn.1 y (h n) D ⟨hD, hD₁⟩ (fun i ↦
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))).trans (hDx i))
  have hQ := openPathFlatQuadratic_covariantShift_eq hq₀ hq₁ y (h n)
  change Q y' - Q y = h n * (∑ i, y i) + h n ^ 2 / 2 * ∑ i, V n i at hQ
  have hy' : (fun i ↦ (s n)⁻¹ * (x + u n) i) = y' := by
    funext i
    change (s n)⁻¹ * (x i + (t / s n) * V n i) = (s n)⁻¹ * x i + h n * V n i
    unfold h
    rw [← show s n ^ 2 = W n from Real.sq_sqrt (hWp n).le]
    field_simp [(hs n).ne']
  have hTilt : openKernelBoundaryTiltVector (m n) (W n) (q n) ⬝ᵥ u n = 0 := by
    rw [openKernelBoundaryTiltVector_dotProduct]
    have he := openPathFlatResponse_rev hq₀ hq₁ (0 : Fin (m n + 1))
    rw [Fin.rev_zero] at he
    change _ * ((t / s n) * V n 0 - (t / s n) * V n (Fin.last (m n))) = 0
    rw [show V n (Fin.last (m n)) = V n 0 from he, sub_self, mul_zero]
  let C₀ := Real.log (kernelReferenceAngularAverage (w n) (z n)
    (0 : Fin (m n + 1) → ℝ) (openKernelClippedAngularRate 0))
  let v := openKernelBoundaryTiltVector (m n) (W n) (q n)
  have hLog (x' : Fin (m n + 1) → ℝ) :
      Real.log (f n x') =
        -W n * openPathCompensatedEnergy (q n) (q n) (fun i ↦ (s n)⁻¹ * x' i) +
          v ⬝ᵥ x' + (H (fun i ↦ (s n)⁻¹ * x' i) - C₀) :=
    log_scaledOpenKernelHomogeneousDensity_eq (z n) x'
  rw [hLog, hLog, hy', dotProduct_add, hTilt, add_zero]
  have hS : (∑ i, y i) = scaledOpenPathEndpoint (W n) x := by unfold y s scaledOpenPathEndpoint; rw [Finset.mul_sum]
  have hEq : -W n * openPathCompensatedEnergy (q n) (q n) y' + v ⬝ᵥ x + (H y' - C₀) -
      (-W n * openPathCompensatedEnergy (q n) (q n) y + v ⬝ᵥ x + (H y - C₀) -
        t * scaledOpenPathEndpoint (W n) x) - ℓ * p n =
      -W n * (E y' - E y) + (H y' - H y - (M n / 2) * (h n * b n)) +
      (t / 2 * b n - t ^ 2 / 2 * ν n - ℓ) * p n := by
    have hE (u : Fin (m n + 1) → ℝ) : openPathCompensatedEnergy (q n) (q n) u = E u + Q u := by
      unfold E Q openPathCompensatedRemainder
      ring
    have hQ' : Q y' = Q y + (h n * (∑ i, y i) + h n ^ 2 / 2 * ∑ i, V n i) :=
      sub_eq_iff_eq_add'.mp hQ
    rw [hE, hE, hQ', hS]
    unfold h p ν ℓ
    change _ = _ + (t / 2 * b n - t ^ 2 / 2 * ((∑ i, V n i) / M n) - _) * (M n / W n)
    field_simp [(hWp n).ne', (hM₀ n).ne']
    ring
  change |-W n * openPathCompensatedEnergy (q n) (q n) y' + v ⬝ᵥ x + (H y' - C₀) -
      (-W n * openPathCompensatedEnergy (q n) (q n) y + v ⬝ᵥ x + (H y - C₀) -
        t * scaledOpenPathEndpoint (W n) x) - ℓ * p n| ≤ _
  rw [hEq]
  have hEnergy : |-W n * (E y' - E y)| ≤
      K * |t| * (D ^ 2 + M n * D ^ 3 + |q n - 2 / 5| * M n * D ^ 2) := by
    rw [abs_mul, abs_neg, abs_of_pos (hWp n)]
    refine (mul_le_mul_of_nonneg_left hER (hWp n).le).trans_eq ?_
    unfold h
    rw [abs_div, abs_of_pos (hWp n)]
    field_simp [(hWp n).ne']
    ring
  have hC' : |(t / 2 * b n - t ^ 2 / 2 * ν n - ℓ) * p n| ≤ (ε / 2) * p n := by
    rw [abs_mul, abs_of_pos (hp n)]
    exact mul_le_mul_of_nonneg_right hCn.le (hp n).le
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hEnergy hPref₃)) hC')).trans_eq (by ring)

end NHBandPoisson
