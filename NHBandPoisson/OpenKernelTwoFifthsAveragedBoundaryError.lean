module

public import NHBandPoisson.OpenPathTiltedBoundaryWeight
public import NHBandPoisson.OpenKernelTwoFifthsThreeFifthsNormalizer
public import NHBandPoisson.OpenPathCompensatedThreeFifthsWidthWeighted
public import NHBandPoisson.OpenPathCompensatedEndpointTilt

/-! The boundary correction is negligible when averaged against the
tilted kernel, including for chains shorter than (W^{1/5}). -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace NHBandPoisson

theorem tendsto_openKernelTwoFifths_tiltedBoundaryIntegral
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) /
      (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ))) atTop (𝓝 0)) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let T (n : ℕ) := openPathTenthRootCutoff (W n)
    let c (n : ℕ) := openKernelThreeFifthsCenter (n := m n) (w n) (z n)
    let d (n : ℕ) := scaledOpenPathCompensatedDensity (n := m n) (2 / 5) (2 / 5) (W n)
      (openKernelWideClippedLogPrefactor (w n) (z n))
    let χ (n : ℕ) := openPathTiltedBoundaryWeight (n := m n) (W n) (2 * T n) t
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    Tendsto (fun n ↦ (∫ x, c n * d n x * χ n x) / Z n) atTop (𝓝 0) := by
  intro W T c d χ Z
  let q : ℝ := 2 / 5
  let C := openPathCoercivityConstant q
  let L : ℝ := 76516
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let s (n : ℕ) := Real.sqrt (W n)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let H' (n : ℕ) (x : Fin (m n + 1) → ℝ) := H n x + openPathEndpointLogTilt t x
  let D (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * d n x
  let E (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenPathCompensatedDensity q q (W n) (H' n) x
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  let U (n : ℕ) := openPathIncrementCube (m n) (T n)
  let Φ (n : ℕ) := openPathBoundaryWeight (n := m n) (2 * T n)
  have hq₀ : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hL₀ : 0 ≤ L := by norm_num [L]
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hWp n)
  have hT₁ (n : ℕ) : 1 ≤ T n := one_le_openPathTenthRootCutoff (hW n)
  have hT (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT₁ n)
  have hT₅ (n : ℕ) : T n ^ 5 = s n := openPathTenthRootCutoff_pow_five (hWp n).le
  have hR (n : ℕ) : T n / s n ≤ 1 := by
    rw [← hT₅]
    exact (div_le_one (pow_pos (hT n) _)).mpr (le_self_pow₀ (hT₁ n) (by norm_num))
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hp₀ := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hS : Tendsto (fun n ↦ M n / T n ^ 6) atTop (𝓝 0) :=
    hScale.congr fun n ↦ by
      change M n / W n ^ (3 / 5 : ℝ) = M n / T n ^ 6
      rw [openPathTenthRootCutoff_pow_six (hWp n).le]
  have hPos (n : ℕ) : 0 < c n := Real.exp_pos _
  have hd (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ D n x := mul_nonneg (hPos n).le (Real.exp_pos _).le
  have he (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ E n x := mul_nonneg (hPos n).le (Real.exp_pos _).le
  have hχ (n : ℕ) : Measurable (χ n) := measurable_openPathTiltedBoundaryWeight _ _ _ _
  have hχ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ χ n x := openPathTiltedBoundaryWeight_nonneg _ _ _ _
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hH' (n : ℕ) : Measurable (H' n) := (hH n).add (measurable_openPathEndpointLogTilt _ _)
  have hLip (n : ℕ) (x y : Fin (m n + 1) → ℝ) : |H n x - H n y| ≤ L * ∑ i, |x i - y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_le _ _ x y
  have hLip' (n : ℕ) (x : Fin (m n + 1) → ℝ) : |H' n x - H' n 0| ≤ (L + |t|) * ∑ i, |x i| := by
    have h := hLip n x 0
    simp only [Pi.zero_apply, sub_zero] at h
    rw [show H' n x - H' n 0 = (H n x - H n 0) +
      (openPathEndpointLogTilt t x - openPathEndpointLogTilt t (0 : Fin (m n + 1) → ℝ)) by unfold H'; ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h (abs_openPathEndpointLogTilt_sub_zero_le t x))
  have hGI (n : ℕ) : Integrable (g n) := integrable_openPathFlatGaussianWeight hq₀ hq₁ (m n)
  have hGM (n : ℕ) : Measurable (g n) := measurable_openPathFlatGaussianWeight q (m n)
  have hg (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < g n x := Real.exp_pos _
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume (hGM n) (hGI n) (hg n)
  have hQ (n : ℕ) : μ n = (normalizedPositiveDensityLaw volume (g n) (hGM n) (hGI n) (hg n) : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq₀ hq₁ (m n) (hGI n)
  have hχ₂ (n : ℕ) : Integrable (fun x ↦ χ n x ^ 2) (μ n) :=
    (integral_openPathFlatGaussian_tiltedBoundaryWeight_sq_le hq₀ hq₁
      (by positivity [(hT n).le]) (W n) t (m n)).1
  have hχL : Tendsto (fun n ↦ ∫ x, χ n x ^ 2 ∂μ n) atTop (𝓝 0) :=
    tendsto_openPathFlatGaussian_tiltedBoundaryWeight_sq hq₀ hq₁ m hm W (fun n ↦ 2 * T n) hWp
      (fun n ↦ by positivity [(hT n).le]) hp₀ t
  have hGauss (n : ℕ) : Integrable (fun x ↦ g n x * χ n x) ∧
      (∫ x, g n x * χ n x) / Z n ≤ Real.sqrt (∫ x, χ n x ^ 2 ∂μ n) := by
    let _ : IsProbabilityMeasure (μ n) := hQ n ▸ inferInstance
    have hL := (memLp_two_iff_integrable_sq (hχ n).aestronglyMeasurable).mpr (hχ₂ n)
    have hJ : Integrable (χ n) (μ n) := hL.integrable (by norm_num)
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all (μ n) (hχ₀ n)) (ae_of_all (μ n) fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      (show MemLp (χ n) (ENNReal.ofReal 2) (μ n) from by simpa using hL) (memLp_const (1 : ℝ))
    simp only [mul_one, Real.rpow_two, one_pow, integral_const, probReal_univ, one_smul,
      ← Real.sqrt_eq_rpow, Real.sqrt_one] at hCS
    have h := integrable_mul_normalizedPositiveDensityLaw volume (hGM n) (hGI n) (hg n) (hQ n ▸ hJ)
    rw [← hQ n] at h
    refine ⟨h.1, ?_⟩
    rw [h.2]
    change (Z n * ∫ x, χ n x ∂μ n) / Z n ≤ _
    rw [mul_comm (Z n), mul_div_cancel_right₀ _ (hZ n).ne']
    exact hCS
  obtain ⟨A, B, K, hK, hA, hB, hCompare⟩ := exists_openPathCenteredSignedComparison_mul
    (q := q) (by norm_num [q]) (by norm_num [q])
  have hComp (n : ℕ) := hCompare (m n) (show q ∈ Icc (0 : ℝ) 1 from ⟨hq₀, hq₁.le⟩)
    (hWp n) (hT n).le (hR n) hL₀ (hH n) (hLip n)
  have hLocal : Tendsto (fun n ↦ (∫ x in U n, |D n x - g n x| * χ n x) / Z n) atTop (𝓝 0) := by
    let J := 4 * ((B + L) * K) ^ 2
    have h := hS.const_mul J
    rw [mul_zero] at h
    have h' : Tendsto (fun n ↦ Real.exp (J * (M n / T n ^ 6)) - 1) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.exp_zero, sub_self] using ((Real.continuous_exp.tendsto 0).comp h).sub_const 1
    have h := ((Real.continuous_sqrt.tendsto 0).comp h').mul ((Real.continuous_sqrt.tendsto 0).comp hχL)
    simp only [Real.sqrt_zero, mul_zero] at h
    refine squeeze_zero (fun n ↦ div_nonneg (integral_nonneg fun x ↦
      mul_nonneg (abs_nonneg _) (hχ₀ n x)) (hZ n).le) (fun n ↦ ?_) h
    refine ((hComp n).1 (χ n) (hχ n) (hχ₀ n) (hχ₂ n)).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)) (Real.sqrt_nonneg _))
    have hU : L ≤ L * T n ^ 2 := le_mul_of_one_le_right hL₀ (one_le_pow₀ (hT₁ n))
    have h' : ((B * T n ^ 2 + L) / s n) * K ≤ (((B + L) * T n ^ 2) / s n) * K :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hU]) (hs n).le) hK.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 2) (by positivity : 0 ≤ 4 * M n)).trans_eq ?_
    unfold J
    rw [← hT₅]
    field_simp [(hT n).ne']
  have hGauge := (tendsto_openPathCompensatedDensity_centered_of_threeFifthsWidth (q := q) (r := q)
    (by norm_num [q]) (by norm_num [q]) hq₀ hq₂.le hL₀ m W hW hWidth hScale H hH hLip).2
  have hTail := tendsto_openPathCompensatedDensity_centered_tail_of_threeFifthsWidth (q := q) (r := q)
    (by norm_num [q]) (by norm_num [q]) hq₀ hq₂.le (add_nonneg hL₀ (abs_nonneg _))
    m W hW hWidth hScale H' hH' hLip' c (fun n ↦ (hPos n).le) hGauge
  have hTail' : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, E n x) / Z n / p n) atTop (𝓝 0) := hTail
  have hSize : Tendsto (fun n ↦ (2 * T n) ^ 2 * p n) atTop (𝓝 0) := by
    have h₄ := (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n ↦ le_self_pow₀ (hT₁ n) (by norm_num : (2 : ℕ) ≠ 0)) (tendsto_openPathTenthRootCutoff hWidth)))
    have h := (hS.mul h₄).const_mul (4 : ℝ)
    simp only [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change 4 * ((M n / T n ^ 6) * (T n ^ 2)⁻¹) = (2 * T n) ^ 2 * (M n / W n)
    rw [← openPathTenthRootCutoff_pow_ten (hWp n).le]
    change _ = (2 * T n) ^ 2 * (M n / T n ^ 10)
    field_simp [(hT n).ne']
    ring
  have hEq (n : ℕ) (x : Fin (m n + 1) → ℝ) : D n x * χ n x = E n x * Φ n x := by
    unfold E H' χ openPathTiltedBoundaryWeight
    rw [scaledOpenPathCompensatedDensity_add_endpointTilt]
    change (c n * d n x) * (Φ n x * _) = c n * (d n x * _) * Φ n x
    ring
  have hDInt : ∀ᶠ n in atTop, Integrable (fun x ↦ D n x * χ n x) ∧ Integrable (E n) := by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)).eventually_ge_atTop (L + |t|)]
      with n hn
    have hI : Integrable (E n) :=
      (integrable_scaledOpenPathCompensatedDensity hq₀ hq₂ hq₀ hq₂.le (hW n) hn (hH' n) (hLip' n)).const_mul _
    have hE : Measurable (E n) := (measurable_scaledOpenPathCompensatedDensity q q (W n) (hH' n)).const_mul _
    have hI' : Integrable (fun x ↦ E n x * Φ n x) := by
      refine (hI.mul_const ((2 * T n) ^ 2)).mono'
        (hE.mul (measurable_openPathBoundaryWeight _ _)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      change ‖E n x * Φ n x‖ ≤ E n x * (2 * T n) ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (he n x) (openPathBoundaryWeight_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (openPathBoundaryWeight_le (by positivity [(hT n).le]) x) (he n x)
    exact ⟨hI'.congr (ae_of_all _ fun x ↦ (hEq n x).symm), hI⟩
  have hExt : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, D n x * χ n x) / Z n) atTop (𝓝 0) := by
    have h := hSize.mul hTail'
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun x ↦
      mul_nonneg (hd n x) (hχ₀ n x)) (hZ n).le) ?_ h
    filter_upwards [hDInt] with n hn
    have he' : IntegrableOn (fun x ↦ (2 * T n) ^ 2 * E n x) (U n)ᶜ := (hn.2.const_mul _).integrableOn
    have hBound := integral_mono hn.1.integrableOn he' (fun x ↦ by
      rw [hEq, mul_comm ((2 * T n) ^ 2)]
      exact mul_le_mul_of_nonneg_left (openPathBoundaryWeight_le (by positivity [(hT n).le]) x) (he n x))
    change _ ≤ ∫ x in (U n)ᶜ, (2 * T n) ^ 2 * E n x at hBound
    rw [integral_const_mul] at hBound
    exact (div_le_div_of_nonneg_right hBound (hZ n).le).trans_eq (by field_simp [(hp n).ne', (hZ n).ne'])
  have hMean := (Real.continuous_sqrt.tendsto 0).comp hχL
  rw [Real.sqrt_zero] at hMean
  have h := (hLocal.add hMean).add hExt
  simp only [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (integral_nonneg fun x ↦ mul_nonneg (hd n x) (hχ₀ n x)) (hZ n).le) ?_ h
  filter_upwards [hDInt] with n hn
  have hUI : Integrable (fun x ↦ |D n x - g n x| * χ n x) := by
    have hi := (hn.1.sub (hGauss n).1).abs
    simp_rw [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (hχ₀ n _)] at hi
    exact hi
  have hPoint (x : Fin (m n + 1) → ℝ) : D n x * χ n x ≤
      |D n x - g n x| * χ n x + g n x * χ n x := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self (D n x - g n x)) (hχ₀ n x)
    rw [sub_mul] at h
    exact (sub_le_iff_le_add).mp h
  have hMid : (∫ x in U n, D n x * χ n x) ≤
      (∫ x in U n, |D n x - g n x| * χ n x) + ∫ x, g n x * χ n x := by
    have hGa := (hGauss n).1
    have hh := integral_mono (μ := volume.restrict (U n))
      hn.1.integrableOn (hUI.add hGa).integrableOn hPoint
    change _ ≤ ∫ x in U n, |D n x - g n x| * χ n x + g n x * χ n x at hh
    rw [integral_add hUI.integrableOn hGa.integrableOn] at hh
    exact hh.trans (add_le_add le_rfl
      (setIntegral_le_integral hGa (ae_of_all _ fun x ↦ mul_nonneg (hg n x).le (hχ₀ n x))))
  rw [← integral_add_compl (measurableSet_openPathIncrementCube _ _) hn.1, add_div]
  have h' := div_le_div_of_nonneg_right hMid (hZ n).le
  rw [add_div] at h'
  exact add_le_add (h'.trans (add_le_add le_rfl (hGauss n).2)) le_rfl

end NHBandPoisson
