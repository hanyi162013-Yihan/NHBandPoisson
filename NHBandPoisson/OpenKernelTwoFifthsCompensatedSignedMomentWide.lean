module

public import NHBandPoisson.OpenKernelTwoFifthsBoundaryLogExpansion
public import NHBandPoisson.OpenKernelTwoFifthsAveragedBoundaryError
public import NHBandPoisson.OpenPathTranslatedCubeTail
public import NHBandPoisson.WeightedDensityTranslationExpansion

/-! The signed endpoint exponential moment of the clipped kernel
comes from the covariant translation and the averaged prefactor drift. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_openKernelTwoFifths_compensated_endpointExpDeficit_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let c (n : ℕ) := openKernelThreeFifthsCenter (n := m n) (w n) (z n)
    let D (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) (W n)
      (openKernelWideClippedLogPrefactor (w n) (z n)) x
    let E (n : ℕ) (x : Fin (m n + 1) → ℝ) := D n x * Real.exp (-t * scaledOpenPathEndpoint (W n) x)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
    (∀ᶠ n in atTop, Integrable (D n) ∧ Integrable (E n)) ∧
      Tendsto (fun n ↦ ((∫ x, D n x) - ∫ x, E n x) / Z n / p n) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := by
  intro W c D E Z p
  let q : ℝ := 2 / 5
  let C := openPathCoercivityConstant q
  let L : ℝ := 76516
  let T (n : ℕ) := openPathTenthRootCutoff (W n)
  let U (n : ℕ) := openPathIncrementCube (m n) (2 * T n)
  let U₀ (n : ℕ) := openPathIncrementCube (m n) (T n)
  let Φ (n : ℕ) := openPathBoundaryWeight (n := m n) (2 * T n)
  let v (n : ℕ) := openKernelCovariantEndpointStep (m n) (W n) t
  let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := D n (x + v n)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  let H' (n : ℕ) (y : Fin (m n + 1) → ℝ) := H n y + openPathEndpointLogTilt (-t) y
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) q
  let ℓ := (5 / 4) * (t - t ^ 2)
  have hq : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hq₂ : q < 2 / 3 := by norm_num [q]
  have hC : 0 < C := openPathCoercivityConstant_pos hq₂
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWp (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hWp n)
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hp₀ := tendsto_length_div_width_of_threeFifthsWidth m W hW hScale
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hH' (n : ℕ) : Measurable (H' n) := (hH n).add (measurable_openPathEndpointLogTilt _ _)
  have hL (n : ℕ) (x y : Fin (m n + 1) → ℝ) : |H n x - H n y| ≤ L * ∑ i, |x i - y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_le _ _ x y
  have hL₀ (n : ℕ) (y : Fin (m n + 1) → ℝ) : |H n y - H n 0| ≤ L * ∑ i, |y i| := by
    simpa only [Pi.zero_apply, sub_zero] using hL n y 0
  have hL' (n : ℕ) (y : Fin (m n + 1) → ℝ) : |H' n y - H' n 0| ≤ (L + |t|) * ∑ i, |y i| := by
    have he : H' n y - H' n 0 =
        (H n y - H n 0) + (openPathEndpointLogTilt (-t) y - openPathEndpointLogTilt (-t) (0 : Fin (m n + 1) → ℝ)) := by
      unfold H'
      ring
    rw [he, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hL₀ n y)
      (by simpa only [abs_neg] using abs_openPathEndpointLogTilt_sub_zero_le (-t) y))
  obtain ⟨hCmp, hGauge⟩ := tendsto_openPathCompensatedDensity_centered_of_threeFifthsWidth (q := q) (r := q)
    (by norm_num [q]) (by norm_num [q]) hq hq₂.le (by norm_num [L]) m W hW hWidth hScale H hH hL
  have hc (n : ℕ) : 0 < c n := Real.exp_pos _
  have hDp (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < D n x := mul_pos (hc n) (Real.exp_pos _)
  have hZ (n : ℕ) : 0 < Z n :=
    integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
      (integrable_openPathFlatGaussianWeight hq hq₁ (m n)) (fun _ ↦ Real.exp_pos _)
  have hEeq (n : ℕ) (x : Fin (m n + 1) → ℝ) :
      E n x = c n * scaledOpenPathCompensatedDensity q q (W n) (H' n) x := by
    unfold H'
    rw [scaledOpenPathCompensatedDensity_add_endpointTilt]
    change (c n * scaledOpenPathCompensatedDensity q q (W n) (H n) x) * _ = _
    rw [mul_assoc]
  have hInt : ∀ᶠ n in atTop, Integrable (D n) ∧ Integrable (E n) := by
    let S (n : ℕ) := (C / 2) * Real.sqrt (W n)
    have hS : Tendsto S atTop atTop := (Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (half_pos hC)
    filter_upwards [hS.eventually_ge_atTop (L + |t|)] with n hn
    have h' : L ≤ S n := (le_add_of_nonneg_right (abs_nonneg _)).trans hn
    refine ⟨(integrable_scaledOpenPathCompensatedDensity hq hq₂ hq hq₂.le (hW n) h' (hH n) (hL₀ n)).const_mul _, ?_⟩
    rw [show E n = (fun x ↦ c n * scaledOpenPathCompensatedDensity q q (W n) (H' n) x) from funext (hEeq n)]
    exact (integrable_scaledOpenPathCompensatedDensity hq hq₂ hq hq₂.le (hW n) hn (hH' n) (hL' n)).const_mul _
  refine ⟨hInt, ?_⟩
  have hShift (n : ℕ) : (∫ x, F n x) = ∫ x, D n x := integral_add_right_eq_self (D n) (v n)
  have hMass : Tendsto (fun n ↦ (∫ x, F n x) / Z n) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hCmp
    filter_upwards [hInt] with n hn
    rw [hShift, Real.dist_eq, ← div_self (hZ n).ne', ← sub_div, abs_div, abs_of_pos (hZ n)]
    apply div_le_div_of_nonneg_right _ (hZ n).le
    rw [← integral_sub hn.1 (integrable_openPathFlatGaussianWeight hq hq₁ (m n))]
    exact abs_integral_le_integral_abs
  have hDTail : Tendsto (fun n ↦ (∫ x in (U₀ n)ᶜ, D n x) / Z n / p n) atTop (𝓝 0) :=
    tendsto_openPathCompensatedDensity_centered_tail_of_threeFifthsWidth (q := q) (r := q)
      (by norm_num [q]) (by norm_num [q]) hq hq₂.le (by norm_num [L]) m W hW hWidth hScale H hH hL₀ c
      (fun n ↦ (hc n).le) hGauge
  obtain ⟨B, hB, hErr⟩ := exists_openKernelTwoFifths_boundaryLogExpansion m w hm hw z hz hScale t
  have hFtail : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F n x) / Z n / p n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg (integral_nonneg fun x ↦
      (hDp n (x + v n)).le) (hZ n).le) (hp n).le) ?_ hDTail
    filter_upwards [hInt, hErr 1 zero_lt_one] with n hn hShift
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (setIntegral_openPathIncrementCube_compl_translate_le hn.1 (fun x ↦ (hDp n x).le) hShift.1)
      (hZ n).le) (hp n).le
  have hETail₀ : Tendsto (fun n ↦ (∫ x in (U₀ n)ᶜ, E n x) / Z n / p n) atTop (𝓝 0) := by
    have h := tendsto_openPathCompensatedDensity_centered_tail_of_threeFifthsWidth (q := q) (r := q)
      (by norm_num [q]) (by norm_num [q]) hq hq₂.le (by positivity [show 0 ≤ L by norm_num [L]])
      m W hW hWidth hScale H' hH' hL' c (fun n ↦ (hc n).le) hGauge
    simpa only [hEeq] using h
  have hEp (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < E n x := mul_pos (hDp n x) (Real.exp_pos _)
  have hEtail : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, E n x) / Z n / p n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg (integral_nonneg fun x ↦
      (hEp n x).le) (hZ n).le) (hp n).le) ?_ hETail₀
    filter_upwards [hInt] with n hn
    have hSubset : (U n)ᶜ ⊆ (U₀ n)ᶜ := compl_subset_compl.mpr fun x hx ↦ by
      have hT : 0 ≤ T n := zero_le_one.trans (one_le_openPathTenthRootCutoff (hW n))
      exact mem_openPathIncrementCube.mpr fun i ↦ (mem_openPathIncrementCube.mp hx i).trans (by linarith only [hT])
    have h := setIntegral_mono_set hn.2.integrableOn (ae_of_all _ fun x ↦ (hEp n x).le) hSubset.eventuallyLE
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (hZ n).le) (hp n).le
  have hFI : ∀ᶠ n in atTop, Integrable (F n) ∧ Integrable (E n) := hInt.mono fun n hn ↦
    ⟨(measurePreserving_add_right volume (v n)).integrable_comp_of_integrable hn.1, hn.2⟩
  have hΦ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ Φ n x := openPathBoundaryWeight_nonneg _ _
  have hΦI : ∀ᶠ n in atTop, Integrable (fun x ↦ E n x * Φ n x) := by
    filter_upwards [hInt] with n hn
    have hEm : Measurable (E n) := by
      rw [show E n = (fun x ↦ c n * scaledOpenPathCompensatedDensity q q (W n) (H' n) x) from funext (hEeq n)]
      exact (measurable_scaledOpenPathCompensatedDensity q q (W n) (hH' n)).const_mul _
    refine (hn.2.mul_const ((2 * T n) ^ 2)).mono' (hEm.mul (measurable_openPathBoundaryWeight _ _)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    change ‖E n x * Φ n x‖ ≤ E n x * (2 * T n) ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (hEp n x).le (hΦ₀ n x))]
    exact mul_le_mul_of_nonneg_left (openPathBoundaryWeight_le
      (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_openPathTenthRootCutoff (hW n)))) x) (hEp n x).le
  have hΦT : Tendsto (fun n ↦ (∫ x, E n x * Φ n x) / Z n) atTop (𝓝 0) := by
    refine (tendsto_openKernelTwoFifths_tiltedBoundaryIntegral m w hm hw z hScale (-t)).congr fun n ↦ ?_
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change D n x * (Φ n x * Real.exp (-t * scaledOpenPathEndpoint (W n) x)) =
        D n x * Real.exp (-t * scaledOpenPathEndpoint (W n) x) * Φ n x
      ring
  have hLocal (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ U n,
      |Real.log (F n x) - Real.log (E n x) - ℓ * p n| ≤ (ε + B * Φ n x) * p n ∧
        |Real.log (F n x) - Real.log (E n x) - ℓ * p n| ≤ 1 := by
    filter_upwards [hErr ε hε] with n hn x hx
    let f := scaledOpenPathCompensatedDensity q q (W n) (H n)
    have h := hn.2 x hx
    have he : Real.log (F n x) - Real.log (E n x) - ℓ * p n =
        Real.log (f (x + v n)) - (Real.log (f x) - t * scaledOpenPathEndpoint (W n) x) - ℓ * p n := by
      change Real.log (c n * f (x + v n)) -
        Real.log ((c n * f x) * Real.exp (-t * scaledOpenPathEndpoint (W n) x)) - ℓ * p n = _
      have hFp (u : Fin (m n + 1) → ℝ) : 0 < f u := Real.exp_pos _
      have hFlog (u : Fin (m n + 1) → ℝ) : Real.log (c n * f u) = Real.log (c n) + Real.log (f u) :=
        Real.log_mul (hc n).ne' (hFp u).ne'
      rw [Real.log_mul (mul_pos (hc n) (hFp x)).ne' (Real.exp_ne_zero _), Real.log_exp, hFlog, hFlog]
      ring
    rw [he]
    exact h
  have hExp := tendsto_integral_density_sub_of_weightedLogExpansion (fun _ ↦ volume) F E U
    (fun _ ↦ measurableSet_openPathIncrementCube _ _) Z p hZ hp hp₀ (fun n x ↦ hDp n (x + v n))
    hEp hFI hMass hFtail hEtail Φ hΦ₀ hΦI hΦT hB hLocal
  refine hExp.congr fun n ↦ ?_
  rw [hShift]

end NHBandPoisson
