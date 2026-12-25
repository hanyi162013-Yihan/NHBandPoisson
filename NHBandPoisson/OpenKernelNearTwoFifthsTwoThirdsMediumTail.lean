module

public import NHBandPoisson.OpenKernelCenteredGaussianShell
public import NHBandPoisson.OpenPathTwoThirdsCutoffs
public import NHBandPoisson.OpenPathCubeShellSummation

/-! Centered shell estimates bridge the twelfth-root and sixth-root
cutoffs whenever the path length is little-o of width to the two-thirds. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openKernelTwoThirdsCenter (n k : ℕ) (z : ℂ) : ℝ :=
  Real.exp (-openKernelClippedLogRatioCenter n k z (openPathTwelfthRootCutoff ((k + 2 : ℕ) : ℝ)))

theorem eventually_openKernel_radius_le_twentyOneFiftieths
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ) {B : ℝ}
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    ∀ᶠ n in atTop, ‖z n‖ ^ 2 ≤ 21 / 50 := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  filter_upwards [hRadius, (Real.tendsto_sqrt_atTop.comp hWidth).eventually_ge_atTop (50 * B)]
    with n hn hW
  have hs : 0 < Real.sqrt (W n) := Real.sqrt_pos.mpr (by unfold W; positivity)
  change 50 * B ≤ Real.sqrt (W n) at hW
  have h := (le_div_iff₀ hs).mpr ((mul_comm _ _).le.trans hn)
  have h' : B / Real.sqrt (W n) ≤ 1 / 50 := (div_le_iff₀ hs).mpr (by linarith only [hW])
  linarith only [h.trans h', le_abs_self (‖z n‖ ^ 2 - (2 / 5 : ℝ))]

theorem tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_exp_medium_tail_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) 
    (P : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ) (hP : ∀ n, Measurable (P n))
    (hI : ∀ᶠ n in atTop, Integrable (fun x ↦ scaledOpenKernelHomogeneousDensity (w n) (z n) x * Real.exp (P n x)))
    (hVI : ∀ n,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      Integrable (fun x ↦ Real.exp (4 * (v ⬝ᵥ x + P n x))) μ)
    (J : ℝ) (hVM : ∀ᶠ n in atTop,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      (∫ x, Real.exp (4 * (v ⬝ᵥ x + P n x)) ∂μ) ≤ Real.exp (4 * J)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathTwelfthRootCutoff (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    Tendsto (fun n ↦ (∫ x in openPathIncrementCube (m n) (T n ^ 2) ∩ (openPathIncrementCube (m n) (T n))ᶜ,
      openKernelTwoThirdsCenter (m n) (w n) (z n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x * Real.exp (P n x)) /
        Z n / p n) atTop (𝓝 0) := by
  intro W T Z p
  let q : ℝ := 2 / 5
  let a := 2 * (1 - q) / 9
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let V (n : ℕ) := T n ^ 2
  let δ (n : ℕ) := |‖z n‖ ^ 2 - q|
  let f (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
    scaledOpenKernelHomogeneousDensity (w n) (z n) x * Real.exp (P n x)
  let c (n : ℕ) := openKernelTwoThirdsCenter (m n) (w n) (z n)
  let d (n : ℕ) (R : ℝ) := openKernelClippedLogRatioCenter (m n) (w n) (z n) R
  have ha : 0 < a := by norm_num [a, q]
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hM (n : ℕ) : 1 ≤ M n := by unfold M; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m n))
  have hp (n : ℕ) : 0 < p n := div_pos (zero_lt_one.trans_le (hM n)) (hWp n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hs₁ (n : ℕ) : 1 ≤ s n := Real.one_le_sqrt.mpr (hW n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hT (n : ℕ) : 1 ≤ T n := one_le_openPathTwelfthRootCutoff (hW n)
  have hTp (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT n)
  have hTL : Tendsto T atTop atTop := tendsto_openPathTwelfthRootCutoff hWidth
  have hT₆ (n : ℕ) : T n ^ 6 = s n := openPathTwelfthRootCutoff_pow_six (hWp n).le
  have hT₁₂ (n : ℕ) : T n ^ 12 = W n := openPathTwelfthRootCutoff_pow_twelve (hWp n).le
  have hTV (n : ℕ) : T n ≤ V n := le_self_pow₀ (hT n) (by norm_num)
  have hVs (n : ℕ) : V n ≤ s n := by unfold V; rw [← hT₆]; exact pow_le_pow_right₀ (hT n) (by norm_num)
  have hFast (j : ℕ) {b : ℝ} (hb : 0 < b) :
      Tendsto (fun n ↦ W n ^ j * Real.exp (-(b * T n ^ 2))) atTop (𝓝 0) :=
    tendsto_width_pow_mul_exp_neg_cutoff_sq_of_pow hT hTL 6
      (fun n ↦ by rw [← pow_mul]; exact hT₁₂ n) j hb
  have hScale' : Tendsto (fun n ↦ M n / T n ^ 8) atTop (𝓝 0) := hScale.congr fun n ↦ by
    rw [show T n ^ 8 = W n ^ (2 / 3 : ℝ) from openPathTwelfthRootCutoff_pow_eight (hWp n).le]
  have hMW : ∀ᶠ n in atTop, M n ≤ W n := by
    filter_upwards [hScale'.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have h := (div_lt_iff₀ (pow_pos (hTp n) 8)).mp hn
    rw [one_mul] at h
    exact h.le.trans ((pow_le_pow_right₀ (hT n) (by norm_num : 8 ≤ 12)).trans_eq (hT₁₂ n))
  have hNear := eventually_openKernel_radius_le_twentyOneFiftieths w hw z hRadius
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight q _) (integrable_openPathFlatGaussianWeight
      (by norm_num [q]) (by norm_num [q]) _) (fun _ ↦ Real.exp_pos _)
  obtain ⟨C, hC, hLog⟩ := exists_openKernelClippedHomogeneousLogRatio_bounds hB
  obtain ⟨K, hK, hShell⟩ := exists_scaledOpenKernelHomogeneousDensity_centered_gaussian_shell_mul_exp_le hB
  let L := 765000 * B + C
  have hL : 0 ≤ L := by unfold L; positivity
  have hBound : ∀ᶠ n in atTop, ∀ R ∈ Icc (T n) (V n), ∀ x : Fin (m n + 1) → ℝ,
      |openKernelClippedHomogeneousLogRatio (w n) (z n) R x| ≤ L * W n ^ 2 := by
    filter_upwards [hNear, hRadius, hMW, hw.eventually_ge_atTop 100] with n hqN hRad hMn hwn R hR x
    have hR₁ : 1 ≤ R := (hT n).trans hR.1
    have hRs : R ≤ s n := hR.2.trans (hVs n)
    have hδ : δ n ≤ B :=
      (le_mul_of_one_le_left (abs_nonneg _) (hs₁ n)).trans hRad
    have h := (hLog (n := m n) hwn (z n) hqN hRad hR₁ hRs).2 x
    have hSum : ∑ i, min |x i| R ≤ M n * R := by
      calc
        _ ≤ ∑ _i : Fin (m n + 1), R := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = _ := by simp [M]
    have hCR : 0 ≤ C * R ^ 2 / s n := by positivity
    refine (h.trans (add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num))
      (mul_le_mul_of_nonneg_left hSum hCR))).trans ?_
    have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
    have hA : 765000 * B ≤ 765000 * B * W n ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hW n))
    have hB' : C * R ^ 2 / s n * (M n * R) ≤ C * W n ^ 2 := by
      calc
        _ = C * M n * (R ^ 3 / s n) := by ring
        _ ≤ C * W n * ((s n) ^ 3 / s n) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hMn hC.le)
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hR₀ hRs _) (hs n).le) (by positivity) (by positivity)
        _ = _ := by
          rw [← show (s n) ^ 2 = W n from Real.sq_sqrt (hWp n).le]
          field_simp [(hs n).ne']
    change _ ≤ L * W n ^ 2
    unfold L
    rw [add_mul]
    exact add_le_add hA hB'
  have hCenter : ∀ᶠ n in atTop, ∀ R ∈ Icc (T n) (V n), |d n R - d n (T n)| ≤ 1 := by
    have h := (hFast 3 (by positivity : 0 < a / 2)).const_mul (4 * L)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds zero_lt_one), hBound, hMW] with n hn hb hMn R hR
    have h₀ := abs_openKernelClippedLogRatioCenter_sub_le (m n) (w n) (z n) hR.1
      (hb (T n) ⟨le_rfl, hTV n⟩) (hb R hR) (hTp n).le
    refine h₀.trans ?_
    have hWg : 2 * (L * W n ^ 2) * (2 * M n * Real.exp (-(a * T n ^ 2 / 2))) ≤
        2 * (L * W n ^ 2) * (2 * W n * Real.exp (-(a * T n ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMn (by norm_num : (0 : ℝ) ≤ 2)) (Real.exp_pos _).le)
      (by positivity : 0 ≤ 2 * (L * W n ^ 2))
    change 4 * L * (W n ^ 3 * Real.exp (-(a / 2 * T n ^ 2))) < 1 at hn
    exact (hWg.trans_eq (by rw [show a * T n ^ 2 / 2 = a / 2 * T n ^ 2 by ring]; ring)).trans hn.le
  have hPad : ∀ᶠ n in atTop, 4 * K * (M n * V n ^ 2 / W n) ≤ a / 16 := by
    have h := hScale'.const_mul (4 * K)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by positivity : 0 < a / 16))] with n hn
    have he : M n * V n ^ 2 / W n = M n / T n ^ 8 := by
      unfold V
      rw [← hT₁₂]
      field_simp [(hTp n).ne']
    rw [he]
    exact hn.le
  have hT₂ : Tendsto (fun n ↦ T n ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hT n) (by norm_num : (2 : ℕ) ≠ 0)) hTL
  have hConst : ∀ᶠ n in atTop, J + 1 ≤ a / 16 * T n ^ 2 := by
    have h := hT₂.const_mul_atTop (by positivity : 0 < a / 16)
    exact h.eventually_ge_atTop _
  let e (n : ℕ) := Real.exp (-(a / 8 * T n ^ 2))
  have hE : Tendsto e atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hT₂.const_mul_atTop (by positivity)))
  have hLimit : Tendsto (fun n ↦ (2 * M n * e n / (1 - e n)) / p n) atTop (𝓝 0) := by
    have h₀ := (hFast 1 (by positivity : 0 < a / 8)).const_mul (2 : ℝ)
    simp only [pow_one, mul_zero, ← mul_assoc] at h₀
    have h₁ : Tendsto (fun n ↦ 1 - e n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hE
    have h := h₀.div h₁ one_ne_zero
    rw [zero_div] at h
    refine h.congr fun n ↦ ?_
    change (2 * W n * e n) / (1 - e n) = (2 * M n * e n / (1 - e n)) / (M n / W n)
    field_simp [(hWp n).ne', (zero_lt_one.trans_le (hM n)).ne']
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg
    (integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (scaledOpenKernelHomogeneousDensity_pos (w n) (z n) x).le) (Real.exp_pos _).le) (hZ n).le) (hp n).le) ?_ hLimit
  filter_upwards [hCenter, hNear, hRadius, hPad, hConst, hw.eventually_ge_atTop 100, hI, hVM]
    with n hCn hqN hRad hPn hConstn hwn hIn hVMn
  have hI : Integrable (fun x ↦ c n * f n x) := hIn.const_mul _
  have hPos (x : Fin (m n + 1) → ℝ) : 0 ≤ c n * f n x :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (scaledOpenKernelHomogeneousDensity_pos _ _ _).le (Real.exp_pos _).le)
  have h := setIntegral_between_openPathIncrementCubes_le_of_shellBounds
    (s := 1) (a := a / 8) zero_lt_one (hTp n) (hTV n) (by positivity) (hZ n).le hI hPos
  have hBound' := h (by
    intro S R hS hR hRV hRS
    have hSp : 0 < S := (hTp n).trans_le hS
    have hRp : 0 < R := (hTp n).trans_le hR
    have hC' := hCn R ⟨hR, hRV⟩
    have hShell' := hShell (n := m n) hwn (z n) hqN hRad hSp.le ((hT n).trans hR) (hRV.trans (hVs n))
      (P n) (hP n) (hVI n) J hVMn
    let U := openPathIncrementCube (m n) R ∩ (openPathIncrementCube (m n) S)ᶜ
    have hEq : c n = Real.exp (d n R - d n (T n)) * Real.exp (-d n R) := by
      rw [← Real.exp_add]
      unfold c openKernelTwoThirdsCenter d
      congr 1
      ring
    simp only [one_mul]
    change (∫ x in U, c n * f n x) ≤ (2 * M n * Real.exp (-(a / 8 * S ^ 2))) * Z n
    rw [hEq]
    simp_rw [mul_assoc (Real.exp (d n R - d n (T n)))]
    rw [integral_const_mul]
    have hShell'' : (∫ x in U, Real.exp (-d n R) * f n x) / Z n ≤
        2 * M n * Real.exp (K * (M n * R ^ 4 / W n) + J - a * S ^ 2 / 4) := by
      simpa only [f, mul_assoc] using hShell'
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (hZ n)).mp hShell'') (Real.exp_pos _).le).trans ?_
    rw [show Real.exp (d n R - d n (T n)) *
        ((2 * M n * Real.exp (K * (M n * R ^ 4 / W n) + J - a * S ^ 2 / 4)) * Z n) =
        (2 * M n * (Real.exp (d n R - d n (T n)) *
          Real.exp (K * (M n * R ^ 4 / W n) + J - a * S ^ 2 / 4))) * Z n by ring, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (hZ n).le
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (zero_le_one.trans (hM n)))
    apply Real.exp_le_exp.mpr
    have hRT : R ^ 4 ≤ 4 * V n ^ 2 * S ^ 2 := by
      rw [show R ^ 4 = R ^ 2 * R ^ 2 by ring]
      refine (mul_le_mul (pow_le_pow_left₀ hRp.le hRV 2) (pow_le_pow_left₀ hRp.le hRS 2)
        (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    have hK' : K * (M n * R ^ 4 / W n) ≤ a / 16 * S ^ 2 := by
      refine (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRT (zero_le_one.trans (hM n))) (hWp n).le) hK.le).trans ?_
      rw [show K * (M n * (4 * V n ^ 2 * S ^ 2) / W n) =
        (4 * K * (M n * V n ^ 2 / W n)) * S ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hPn (sq_nonneg _)
    have hB' : J + 1 ≤ a / 16 * S ^ 2 :=
      hConstn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hTp n).le hS 2) (by positivity))
    linarith only [(le_abs_self _).trans hC', hK', hB'])
  simp only [one_mul] at hBound'
  have h := div_le_div_of_nonneg_right ((div_le_iff₀ (hZ n)).mpr hBound') (hp n).le
  simpa only [f, mul_assoc] using h

theorem tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_medium_tail_of_twoThirdsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathTwelfthRootCutoff (W n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) := ((m n + 1 : ℕ) : ℝ) / W n
    Tendsto (fun n ↦ (∫ x in openPathIncrementCube (m n) (T n ^ 2) ∩ (openPathIncrementCube (m n) (T n))ᶜ,
      openKernelTwoThirdsCenter (m n) (w n) (z n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x) /
        Z n / p n) atTop (𝓝 0) := by
  intro W T Z p
  let q : ℝ := 2 / 5
  let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  obtain ⟨D, hD, hTilt⟩ := exists_openPathFlatGaussian_linearExpMoment_le
    (q := q) (by norm_num [q]) (by norm_num [q])
  let J := 2 * D * B ^ 2
  have hI (n : ℕ) := (openPathFlatGaussian_linearExpMoment (by norm_num [q] : 0 ≤ q)
    (by norm_num [q]) (v n) 4).1
  have hM : ∀ᶠ n in atTop, (∫ x, Real.exp (4 * (v n ⬝ᵥ x)) ∂μ n) ≤ Real.exp (4 * J) := by
    filter_upwards [hRadius] with n hn
    have hv : (∑ i, |v n i|) ≤ B := (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
      ((mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans (by linarith only [hB]))
    refine (hTilt (v n) 4).trans (Real.exp_le_exp.mpr ?_)
    have hPow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hv 2
    calc
      _ ≤ D * B ^ 2 * (4 : ℝ) ^ 2 / 2 := by gcongr
      _ = _ := by unfold J; ring
  have h := tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_exp_medium_tail_of_twoThirdsWidth
    m w hw z hScale hB hRadius (fun _ _ ↦ 0) (fun _ ↦ measurable_const)
    (Eventually.of_forall fun n ↦ by simpa only [Real.exp_zero, mul_one] using
      integrable_scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n))
    (fun n ↦ by simpa only [add_zero] using hI n) J (by simpa only [add_zero] using hM)
  simpa only [Real.exp_zero, mul_one] using h

end NHBandPoisson
