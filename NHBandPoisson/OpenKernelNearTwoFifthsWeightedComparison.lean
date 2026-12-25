module

public import NHBandPoisson.OpenKernelNearTwoFifthsThreeFifthsTail
public import NHBandPoisson.OpenKernelNearTwoFifthsCorrectedDensity
public import NHBandPoisson.OpenPathFlatGaussianWeightedTail
public import NHBandPoisson.OpenPathCenteredVaryingLipschitzComparison

/-! The centered comparison preserves integrals of weighted observations. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

open PlanarPoissonSample

def openKernelNearTwoFifthsThreeFifthsCenter {m : ℕ} (w : ℕ) (z : ℂ) : ℝ :=
  let W : ℝ := (w + 2 : ℕ)
  let T := openPathTenthRootCutoff W
  let H := openPathSpectrallyCorrectedLogPrefactor (‖z‖ ^ 2) (2 / 5) W (T / Real.sqrt W)
    (openKernelWideClippedLogPrefactor (n := m) w z)
  Real.exp (-openPathSignedErrorCenter (2 / 5) (2 / 5) W T H)

theorem tendsto_openKernelNearTwoFifths_centered_weighted_difference
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ))
     ) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (χ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hχ : ∀ n, Measurable (χ n)) (hχ₀ : ∀ n x, 0 ≤ χ n x)
    {K t J : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hBound : ∀ᶠ n in atTop, ∀ x, χ n x ≤
      K * Real.exp (t * ((Real.sqrt ((w n + 2 : ℕ) : ℝ))⁻¹ * ∑ i, |x i|)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)))
    (hWeight : ∀ᶠ n in atTop,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      let ψ (x : Fin (m n + 1) → ℝ) := Real.exp (v ⬝ᵥ x) * χ n x
      Integrable (fun x ↦ ψ x ^ 2) μ ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ J) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let c (n : ℕ) := openKernelNearTwoFifthsThreeFifthsCenter (m := m n) (w n) (z n)
    let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x
    let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    (∀ᶠ n in atTop, Integrable (fun x ↦ F n x * χ n x) ∧ Integrable (fun x ↦ G n x * χ n x)) ∧
      Tendsto (fun n ↦ (∫ x, |F n x - G n x| * χ n x) / Z n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, c n ≤ Real.exp ((2 * (1 - 2 / 5) / 9) / 16 * openPathTenthRootCutoff (W n) ^ 2)) := by
  intro W v c F G Z
  let q : ℝ := 2 / 5
  let s (n : ℕ) := Real.sqrt (W n)
  let T (n : ℕ) := openPathTenthRootCutoff (W n)
  let R (n : ℕ) := T n / s n
  let U (n : ℕ) := openPathIncrementCube (m n) (T n)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let δ (n : ℕ) := |‖z n‖ ^ 2 - q|
  let a := 2 * (1 - q) / 9
  let C := openPathCoercivityConstant q
  let L : ℝ := 76516
  let H₀ (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let H (n : ℕ) := openPathSpectrallyCorrectedLogPrefactor (‖z n‖ ^ 2) q (W n) (R n) (H₀ n)
  let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
  let d (n : ℕ) := scaledOpenPathCompensatedDensity q q (W n) (H n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (v n ⬝ᵥ x)
  let P (n : ℕ) (x : Fin (m n + 1) → ℝ) := ψ n x * χ n x
  let p (n : ℕ) := M n / W n
  let φ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (t * ((s n)⁻¹ * ∑ i, |x i|))
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  have hq₀ : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hq' : 1 / 4 ≤ q := by norm_num [q]
  have hq'' : q ≤ 1 / 2 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have ha : 0 < a := by norm_num [a, q]
  have hW₁ (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW₁ n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hδ (n : ℕ) : 0 ≤ δ n := abs_nonneg _
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hSL : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hTL : Tendsto T atTop atTop := tendsto_openPathTenthRootCutoff hWidth
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW₁ n)
  have hT₀ (n : ℕ) : 0 ≤ T n := zero_le_one.trans (hT₁ n)
  have hT₅ (n : ℕ) : T n ^ 5 = s n := openPathTenthRootCutoff_pow_five (hWp n).le
  have hR (n : ℕ) : R n ∈ Icc 0 1 := by
    refine ⟨div_nonneg (hT₀ n) (hs n).le, ?_⟩
    unfold R
    rw [← hT₅]
    exact (div_le_one (pow_pos (zero_lt_one.trans_le (hT₁ n)) _)).mpr
      (le_self_pow₀ (hT₁ n) (by norm_num))
  have hTsmall (n : ℕ) : T n ≤ s n := (div_le_one (hs n)).mp (hR n).2
  have hRL : Tendsto R atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (4 : ℕ) ≠ 0)) hTL)
    refine h.congr fun n ↦ ?_
    change (T n ^ 4)⁻¹ = T n / s n
    rw [← hT₅]
    field_simp [(zero_lt_one.trans_le (hT₁ n)).ne']
  have hMW := tendsto_length_div_width_of_threeFifthsWidth m W hW₁ hScale
  have hδL : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hSL).const_mul B
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall hδ) ?_ h
    filter_upwards [hRadius] with n hn
    change δ n ≤ B * (s n)⁻¹
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (hs n)).mpr ((mul_comm (δ n) (s n)).le.trans hn)
  have hp (n : ℕ) : 0 < p n := div_pos (by unfold M; positivity) (hWp n)
  have hgI (n : ℕ) : Integrable (g n) := integrable_openPathFlatGaussianWeight hq₀ hq₁ _
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n)) (hgI n) (fun _ ↦ Real.exp_pos _)
  have hv : ∀ᶠ n in atTop, (∑ i, |v n i|) ≤ B := by
    filter_upwards [hRadius] with n hn
    exact (sum_abs_openKernelBoundaryTiltVector_le (m n) (W n) (‖z n‖ ^ 2)).trans
      ((mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans (by linarith only [hB]))
  have hψ (n : ℕ) : Measurable (ψ n) := by unfold ψ dotProduct; fun_prop
  have hP (n : ℕ) : Measurable (P n) := (hψ n).mul (hχ n)
  have hP₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ P n x := mul_nonneg (Real.exp_pos _).le (hχ₀ n x)
  have hV (n : ℕ) {S : Set (Fin (m n + 1) → ℝ)} (hS : MeasurableSet S)
      (hInt : Integrable (fun x ↦ P n x ^ 2) (μ n)) :=
    openPathFlatGaussian_weighted_setIntegral_le hq₀ hq₁ hS (hP n) (hP₀ n) hInt
  have hGmass : ∀ᶠ n in atTop, (∫ x, G n x * χ n x) / Z n ≤ Real.sqrt J := by
    filter_upwards [hWeight] with n hn
    let _ : IsProbabilityMeasure (μ n) := by
      unfold μ
      rw [openPathFlatQuadraticIncrementLaw]
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have h := (hV n MeasurableSet.univ hn.1).2
    rw [setIntegral_univ, show (μ n).real univ = 1 by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one], Real.sqrt_one, one_mul] at h
    rw [show (fun x ↦ g n x * P n x) = fun x ↦ G n x * χ n x from funext fun _ ↦ (mul_assoc _ _ _).symm] at h
    exact h.trans (Real.sqrt_le_sqrt hn.2)
  have hH (n : ℕ) : Measurable (H n) :=
    measurable_openPathSpectrallyCorrectedLogPrefactor _ _ _ _
      (measurable_openKernelWideClippedLogPrefactor _ _)
  obtain ⟨D, hD, hLip'⟩ := exists_abs_openPathSpectrallyCorrectedLogPrefactor_sub_le
  have hLip : ∀ᶠ n in atTop, ∀ x y, |H n x - H n y| ≤ (L + (D * B) * T n) * ∑ i, |x i - y i| := by
    filter_upwards [hRadius] with n hn x y
    have hH₀ (x y : Fin (m n + 1) → ℝ) : |H₀ n x - H₀ n y| ≤ L * ∑ i, |x i - y i| :=
      abs_openKernelWideClippedLogPrefactor_sub_le (w n) (z n) x y
    have hCoeff : D * W n * δ n * R n ≤ (D * B) * T n := by
      have hEq : D * W n * δ n * R n = (D * (s n * δ n)) * T n := by
        unfold R
        rw [← show (s n) ^ 2 = W n from Real.sq_sqrt (hWp n).le]
        field_simp [(hs n).ne']
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hD.le) (hT₀ n)
    exact (hLip' (hWp n).le (hR n) hH₀ x y).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hCoeff) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  obtain ⟨hLoc, hc⟩ := tendsto_openPathCompensatedDensity_centered_varyingLipschitz_weighted_cube hq' hq''
    ⟨hq₀, hq₁.le⟩ (by norm_num [L]) (by positivity : 0 ≤ D * B) m W hW₁ hScale H P hH hLip hP hP₀ hWeight
  let E (n : ℕ) := 765000 * δ n
  have hE (n : ℕ) : 0 ≤ E n := by unfold E; positivity [hδ n]
  have hEL : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero] using hδL.const_mul (765000 : ℝ)
  have hqNear : ∀ᶠ n in atTop, ‖z n‖ ^ 2 ≤ 21 / 50 := by
    filter_upwards [hδL.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 50))] with n hn
    change δ n < 1 / 50 at hn
    have hh : ‖z n‖ ^ 2 - q ≤ δ n := le_abs_self _
    unfold q at hh
    linarith only [hn, hh]
  have hc₀ (n : ℕ) : 0 < c n := Real.exp_pos _
  have hDInt : ∀ᶠ n in atTop, Integrable (d n) := by
    have h := ((tendsto_inv_atTop_zero.comp hSL).const_mul L).add (hRL.const_mul (D * B))
    simp only [mul_zero, add_zero] at h
    filter_upwards [hLip, h.eventually (Iio_mem_nhds (half_pos hC))] with n hLn hn
    have hL' : L + (D * B) * T n ≤ (C / 2) * s n := by
      apply (div_le_iff₀ (hs n)).mp
      rw [add_div, mul_div_assoc, div_eq_mul_inv]
      exact hn.le
    refine integrable_scaledOpenPathCompensatedDensity hq₀ hq₂ hq₀ hq₂.le (hW₁ n) hL' (hH n) ?_
    intro x
    simpa only [Pi.zero_apply, sub_zero] using hLn x 0
  obtain ⟨hFInt, hFTail⟩ := integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_threeFifthsWidth
    m w hw z hScale hB hRadius t ht c (fun n ↦ (hc₀ n).le) hc
  have hFGInt : ∀ᶠ n in atTop, Integrable (fun x ↦ F n x * χ n x) ∧ Integrable (fun x ↦ G n x * χ n x) := by
    filter_upwards [hFInt, hBound, hWeight] with n hFn hBn hWn
    have hfM := measurable_scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
    have hFg : Measurable (fun x ↦ F n x * χ n x) := (hfM.const_mul _).mul (hχ n)
    constructor
    · refine ((hFn.const_mul (c n * K)).div_const (p n)).mono' hFg.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      change ‖F n x * χ n x‖ ≤ (c n * K) * (f n x * φ n x) / p n
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hc₀ n).le
        (scaledOpenKernelHomogeneousDensity_pos _ _ _).le) (hχ₀ n x))]
      refine (mul_le_mul_of_nonneg_left (hBn x) (mul_nonneg (hc₀ n).le
        (scaledOpenKernelHomogeneousDensity_pos _ _ _).le)).trans_eq ?_
      change (c n * f n x) * (K * φ n x / p n) = _
      ring
    · have h := (hV n MeasurableSet.univ hWn.1).1
      exact h.congr (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
  have hLocal : Tendsto (fun n ↦ (∫ x in U n, |F n x - G n x| * χ n x) / Z n) atTop (𝓝 0) := by
    have hLimit := (hLoc.const_mul (Real.exp 1)).add (hEL.const_mul (2 * Real.sqrt J))
    simp only [mul_zero, add_zero] at hLimit
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hχ₀ n x)) (hZ n).le) ?_ hLimit
    filter_upwards [hqNear, hw.eventually_ge_atTop 100, hEL.eventually (Iio_mem_nhds zero_lt_one), hGmass,
      hv, hDInt, hBound, hFGInt] with n hqN hwn hEn hGn hvn hDn hBn hFGn
    have hU : MeasurableSet (U n) := measurableSet_openPathIncrementCube _ _
    have hSmall : E n ≤ 1 := hEn.le
    have hPoint (x : Fin (m n + 1) → ℝ) (hx : x ∈ U n) :
        |c n * f n x - G n x| ≤ Real.exp 1 * (|c n * d n x - g n x| * ψ n x) + 2 * E n * G n x := by
      let Δ := Real.log (f n x) - Real.log (d n x) - v n ⬝ᵥ x
      have he := abs_log_scaledOpenKernelHomogeneousDensity_sub_spectralCorrection_near_twoFifths
        hwn (z n) hqN (hT₀ n) (hTsmall n) hx
      have hH' : H₀ n = openKernelClippedLogPrefactor (w n) (z n) := by
        funext y
        simp [H₀, openKernelWideClippedLogPrefactor, hwn]
      have hΔ : |Δ| ≤ E n := by
        unfold Δ d H
        rw [hH']
        exact he
      have hExp : Real.exp Δ * (ψ n x * d n x) = f n x := by
        have hd₀ : 0 < d n x := Real.exp_pos _
        unfold Δ ψ
        rw [Real.exp_sub, Real.exp_sub, Real.exp_log (scaledOpenKernelHomogeneousDensity_pos _ _ _), Real.exp_log hd₀]
        field_simp [hd₀.ne', Real.exp_ne_zero]
        rfl
      have hDiff : c n * f n x - G n x =
          Real.exp Δ * ((c n * d n x - g n x) * ψ n x) + (Real.exp Δ - 1) * G n x := by
        rw [← hExp]
        change _ - g n x * ψ n x = _ + (Real.exp Δ - 1) * (g n x * ψ n x)
        ring
      rw [hDiff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos Δ), abs_of_pos (Real.exp_pos _),
        abs_of_pos (openPathFlatLinearTiltedWeight_pos q (v n) x)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hΔ.trans hSmall))) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
        (mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_le (hΔ.trans hSmall)).trans
          (mul_le_mul_of_nonneg_left hΔ (by norm_num))) (openPathFlatLinearTiltedWeight_pos q (v n) x).le)
    have hEInt : IntegrableOn (fun x ↦ |c n * d n x - g n x| * P n x) (U n) := by
      have hEM : Measurable (fun x ↦ |c n * d n x - g n x| * P n x) :=
        (continuous_abs.measurable.comp
          (((measurable_scaledOpenPathCompensatedDensity q q (W n) (hH n)).const_mul (c n)).sub
            (measurable_openPathFlatGaussianWeight q _))).mul (hP n)
      let A := Real.exp (B * T n) * (K * Real.exp (t * ((s n)⁻¹ * (M n * T n))) / p n)
      refine (((hDn.const_mul (c n)).sub (hgI n)).abs.mul_const A).integrableOn.mono'
        hEM.aestronglyMeasurable (ae_restrict_of_forall_mem hU fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hP₀ n x))]
      have hV : v n ⬝ᵥ x ≤ B * T n := by
        unfold dotProduct
        calc
          _ ≤ ∑ i, |v n i| * T n := Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (mem_openPathIncrementCube.mp hx i) (abs_nonneg _))
          _ = (∑ i, |v n i|) * T n := (Finset.sum_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hvn (hT₀ n)
      have hSum : (∑ i, |x i|) ≤ M n * T n := by
        calc
          _ ≤ ∑ _i : Fin (m n + 1), T n :=
            Finset.sum_le_sum fun i _ ↦ mem_openPathIncrementCube.mp hx i
          _ = _ := by simp [M]
      have hχB : χ n x ≤ K * Real.exp (t * ((s n)⁻¹ * (M n * T n))) / p n :=
        (hBn x).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr (hs n).le)) ht)) hK) (hp n).le)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr hV) hχB (hχ₀ n x)
        (Real.exp_pos _).le) (abs_nonneg _)
    have hAbsI : Integrable (fun x ↦ |F n x - G n x| * χ n x) := by
      have h := (hFGn.1.sub hFGn.2).abs
      exact h.congr (ae_of_all _ fun x ↦ by
        change |F n x * χ n x - G n x * χ n x| = _
        rw [← sub_mul, abs_mul, abs_of_nonneg (hχ₀ n x)])
    have hPt (x : Fin (m n + 1) → ℝ) (hx : x ∈ U n) :
        |F n x - G n x| * χ n x ≤
          Real.exp 1 * (|c n * d n x - g n x| * P n x) + 2 * E n * (G n x * χ n x) := by
      refine (mul_le_mul_of_nonneg_right (hPoint x hx) (hχ₀ n x)).trans_eq ?_
      unfold P
      ring
    have hI := setIntegral_mono_on hAbsI.integrableOn
      ((hEInt.const_mul (Real.exp 1)).add (hFGn.2.const_mul (2 * E n)).integrableOn) hU hPt
    change _ ≤ ∫ x in U n, Real.exp 1 * (|c n * d n x - g n x| * P n x) + 2 * E n * (G n x * χ n x) at hI
    rw [integral_add (hEInt.const_mul _) (hFGn.2.const_mul _).integrableOn, integral_const_mul, integral_const_mul] at hI
    have hG' : (∫ x in U n, G n x * χ n x) / Z n ≤ Real.sqrt J :=
      (div_le_div_of_nonneg_right
        (setIntegral_le_integral hFGn.2 (ae_of_all _ fun x ↦
          mul_nonneg (openPathFlatLinearTiltedWeight_pos q (v n) x).le (hχ₀ n x))) (hZ n).le).trans hGn
    have h := div_le_div_of_nonneg_right hI (hZ n).le
    rw [add_div, mul_div_assoc, mul_div_assoc] at h
    change (∫ x in U n, |F n x - G n x| * χ n x) / Z n ≤
      Real.exp 1 * ((∫ x in U n, |c n * d n x - g n x| * P n x) / Z n) + 2 * Real.sqrt J * E n
    exact h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hG' (by positivity [hE n]))).trans_eq (by ring))
  have hFT : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F n x * χ n x) / Z n) atTop (𝓝 0) := by
    have h := hFTail.const_mul K
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (hc₀ n).le
        (scaledOpenKernelHomogeneousDensity_pos _ _ _).le) (hχ₀ n x)) (hZ n).le) ?_ h
    filter_upwards [hFGInt, hFInt, hBound] with n hFGn hFn hBn
    have hFI : Integrable (fun x ↦ (K / p n) * (c n * (f n x * φ n x))) :=
      (hFn.const_mul (c n)).const_mul (K / p n)
    have hI := setIntegral_mono_on hFGn.1.integrableOn hFI.integrableOn
      (measurableSet_openPathIncrementCube (m n) (T n)).compl fun x _ ↦
      (mul_le_mul_of_nonneg_left (hBn x) (mul_nonneg (hc₀ n).le
        (scaledOpenKernelHomogeneousDensity_pos _ _ _).le)).trans_eq (by
          change (c n * f n x) * (K * φ n x / p n) = _
          ring)
    have hI' := div_le_div_of_nonneg_right hI (hZ n).le
    rw [integral_const_mul, mul_div_assoc] at hI'
    exact hI'.trans_eq (by ring)
  have hGT : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, G n x * χ n x) / Z n) atTop (𝓝 0) := by
    let e (n : ℕ) := Real.exp (-(a * T n ^ 2 / 2))
    have hL : Tendsto (fun n ↦ 2 * W n * e n) atTop (𝓝 0) := by
      have h := (tendsto_width_pow_mul_exp_neg_openPathTenthRootCutoff_sq W hW₁ hWidth 1
        (by positivity : 0 < a / 2)).const_mul (2 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      change 2 * (W n ^ 1 * Real.exp (-(a / 2 * T n ^ 2))) = _
      rw [pow_one, show a / 2 * T n ^ 2 = a * T n ^ 2 / 2 by ring, mul_assoc]
    have h := ((Real.continuous_sqrt.tendsto 0).comp hL).mul_const (Real.sqrt J)
    simp only [Real.sqrt_zero, zero_mul, Function.comp_def] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (integral_nonneg fun x ↦ mul_nonneg (openPathFlatLinearTiltedWeight_pos q (v n) x).le (hχ₀ n x)) (hZ n).le) ?_ h
    filter_upwards [hWeight, hMW.eventually (Iio_mem_nhds zero_lt_one)] with n hn hM'
    have hM : M n ≤ W n := by
      change M n / W n < 1 at hM'
      simpa only [one_mul] using ((div_lt_iff₀ (hWp n)).mp hM').le
    have hh := (hV n (measurableSet_openPathIncrementCube (m n) (T n)).compl hn.1).2
    rw [show (fun x ↦ g n x * P n x) = fun x ↦ G n x * χ n x from
      funext fun _ ↦ (mul_assoc _ _ _).symm] at hh
    have hTail := measureReal_openPathFlatQuadraticIncrementLaw_map_ofLp_cube_compl_le hq₀ hq₁ zero_lt_one (hT₀ n) (m n)
    rw [one_mul] at hTail
    exact hh.trans (mul_le_mul (Real.sqrt_le_sqrt (hTail.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (Real.exp_pos _).le)))
      (Real.sqrt_le_sqrt hn.2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨hFGInt, ?_, hc⟩
  have hTotal := (hLocal.add hFT).add hGT
  simp only [add_zero] at hTotal
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hχ₀ n x)) (hZ n).le) ?_ hTotal
  filter_upwards [hFGInt] with n hn
  have hU := measurableSet_openPathIncrementCube (m n) (T n)
  have hAbsI : Integrable (fun x ↦ |F n x - G n x| * χ n x) :=
    (hn.1.sub hn.2).abs.congr (ae_of_all _ fun x ↦ by
      change |F n x * χ n x - G n x * χ n x| = _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hχ₀ n x)])
  have hTail : (∫ x in (U n)ᶜ, |F n x - G n x| * χ n x) ≤
      (∫ x in (U n)ᶜ, F n x * χ n x) + ∫ x in (U n)ᶜ, G n x * χ n x := by
    rw [← integral_add hn.1.integrableOn hn.2.integrableOn]
    exact setIntegral_mono_on hAbsI.integrableOn (hn.1.add hn.2).integrableOn hU.compl fun x _ ↦
      (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (mul_nonneg (hc₀ n).le (scaledOpenKernelHomogeneousDensity_pos _ _ _).le),
          abs_of_pos (openPathFlatLinearTiltedWeight_pos q (v n) x)])) (hχ₀ n x)).trans_eq (by ring)
  rw [← integral_add_compl hU hAbsI, add_div]
  have hb := div_le_div_of_nonneg_right hTail (hZ n).le
  rw [add_div] at hb
  exact (add_le_add le_rfl hb).trans_eq (by ring)

theorem tendsto_openKernelNearTwoFifths_centered_difference_and_gauge
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let c (n : ℕ) := openKernelNearTwoFifthsThreeFifthsCenter (m := m n) (w n) (z n)
    let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x
    let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    Tendsto (fun n ↦ (∫ x, |F n x - G n x|) / Z n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, c n ≤ Real.exp ((2 * (1 - 2 / 5) / 9) / 16 * openPathTenthRootCutoff (W n) ^ 2)) := by
  intro W v c F G Z
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hp (n : ℕ) : 0 < ((m n + 1 : ℕ) : ℝ) / W n := div_pos (by positivity) (zero_lt_one.trans_le (hW n))
  have hMW := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hv : ∀ᶠ n in atTop, (∑ i, |v n i|) ≤ B := by
    filter_upwards [hRadius] with n hn
    exact (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
      ((mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans (by linarith only [hB]))
  obtain ⟨D, hD, hMoment⟩ := exists_openPathFlatGaussian_linearExpMoment_le
    (q := 2 / 5) (by norm_num) (by norm_num)
  let J := Real.exp (2 * D * B ^ 2)
  have hWeight : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (v n ⬝ᵥ x) ^ 2) (μ n) ∧
      (∫ x, Real.exp (v n ⬝ᵥ x) ^ 2 ∂μ n) ≤ J := by
    filter_upwards [hv] with n hn
    simp_rw [pow_two, ← Real.exp_add, ← two_mul]
    refine ⟨(openPathFlatGaussian_linearExpMoment (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) (v n) 2).1,
      (hMoment (v n) 2).trans (Real.exp_le_exp.mpr ?_)⟩
    have hPow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hn 2
    calc
      _ ≤ D * B ^ 2 * (2 : ℝ) ^ 2 / 2 := by gcongr
      _ = _ := by ring
  have hBound : ∀ᶠ n in atTop, ∀ x : Fin (m n + 1) → ℝ,
      1 ≤ 1 * Real.exp (0 * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|)) / (((m n + 1 : ℕ) : ℝ) / W n) := by
    filter_upwards [hMW.eventually (Iio_mem_nhds zero_lt_one)] with n hn x
    simpa only [zero_mul, Real.exp_zero, one_mul, le_div_iff₀ (hp n)] using (show _ ≤ (1 : ℝ) from hn.le)
  have h := tendsto_openKernelNearTwoFifths_centered_weighted_difference m w hw z hScale hB hRadius
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ zero_le_one) zero_le_one le_rfl hBound
    (by simpa only [mul_one] using hWeight)
  exact ⟨by simpa only [mul_one] using h.2.1, h.2.2⟩

theorem tendsto_openKernelNearTwoFifths_centered_difference
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let c (n : ℕ) := openKernelNearTwoFifthsThreeFifthsCenter (m := m n) (w n) (z n)
    let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x
    let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    Tendsto (fun n ↦ (∫ x, |F n x - G n x|) / Z n) atTop (𝓝 0) :=
  (tendsto_openKernelNearTwoFifths_centered_difference_and_gauge m w hw z hScale hB hRadius).1

end NHBandPoisson
