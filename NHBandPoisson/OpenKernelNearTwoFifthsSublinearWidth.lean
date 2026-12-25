module

public import NHBandPoisson.OpenKernelNearTwoFifthsSublinearWidthEndpointTail
public import NHBandPoisson.OpenKernelCenteredCutoffComparison

/-! The actual kernel and the boundary-tilted Gaussian are close in
total variation throughout the sublinear path range. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_openKernelNearTwoFifths_centered_weighted_difference_of_sublinearWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (χ : (n : ℕ) → (Fin (m n + 1) → ℝ) → ℝ)
    (hχ : ∀ n, Measurable (χ n)) (hχ₀ : ∀ n x, 0 ≤ χ n x) {J : ℝ}
    (hWeight : ∀ᶠ n in atTop,
      let v := openKernelBoundaryTiltVector (m n) ((w n + 2 : ℕ) : ℝ) (‖z n‖ ^ 2)
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      let ψ (x : Fin (m n + 1) → ℝ) := Real.exp (v ⬝ᵥ x) * χ n x
      Integrable (fun x ↦ ψ x ^ 2) μ ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ J)
    (hActual :
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
        openKernelLogSquaredWidthCenter (m n) (w n) (z n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      ∀ᶠ n in atTop, Integrable (fun x ↦ F n x * χ n x))
    (hTail :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let T (n : ℕ) := openPathLogCubeCutoff (W n)
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
        openKernelLogSquaredWidthCenter (m n) (w n) (z n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ, F n x * χ n x) / Z n) atTop (𝓝 0)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      openKernelLogSquaredWidthCenter (m n) (w n) (z n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
    let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    (∀ᶠ n in atTop, Integrable (fun x ↦ G n x * χ n x)) ∧
      Tendsto (fun n ↦ (∫ x, |F n x - G n x| * χ n x) / Z n) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let T (n : ℕ) := openPathLogCubeCutoff (W n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hFast : Tendsto (fun n ↦ W n * Real.exp (-((1 / 15) * T n ^ 2))) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_width_pow_mul_exp_neg_openPathLogCubeCutoff_sq hWidth 1
      (b := 1 / 15) (by norm_num)
  let B (n : ℕ) :=
    ∫ x : Fin (m n + 1) → ℝ, Real.exp (2 * (openKernelClippedHomogeneousLogRatio (w n) (z n) (T n) x -
      openKernelClippedLogRatioCenter (m n) (w n) (z n) (T n)))
      ∂((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))
  have hB₀ : Tendsto B atTop (𝓝 1) :=
    tendsto_integral_exp_centered_openKernelClippedHomogeneousLogRatio_of_sublinearWidth m w hw z hScale hB hRadius 2
  have hA : Tendsto (fun n ↦ Real.log (B n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hB₀
  have hExp : ∀ᶠ n in atTop, B n ≤ Real.exp (Real.log (B n)) := by
    filter_upwards [hB₀.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
    rw [Real.exp_log hn]
  exact tendsto_openKernelNearTwoFifths_centered_weighted_difference_of_centered_exp_cutoff m w hw z T
    (fun n ↦ one_le_openPathLogCubeCutoff (hW n)) (fun n ↦ openPathLogCubeCutoff_le_sqrt (W n))
    hScale hFast hB hRadius (fun n ↦ Real.log (B n)) hA hExp χ hχ hχ₀ hWeight hActual hTail

theorem tendsto_openKernelNearTwoFifths_centered_difference_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let F (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      openKernelLogSquaredWidthCenter (m n) (w n) (z n) * scaledOpenKernelHomogeneousDensity (w n) (z n) x
    let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    Tendsto (fun n ↦ (∫ x, |F n x - G n x|) / Z n) atTop (𝓝 0) := by
  intro W v F G Z
  let q : ℝ := 2 / 5
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let T (n : ℕ) := openPathLogCubeCutoff (W n)
  let U (n : ℕ) := openPathIncrementCube (m n) (T n)
  let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (m n)).map (fun x ↦ x.ofLp)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hp (n : ℕ) : 0 < M n / W n :=
    div_pos (by unfold M; positivity) (zero_lt_one.trans_le (hW n))
  have hMW : Tendsto (fun n ↦ M n / W n) atTop (𝓝 0) := hScale
  obtain ⟨D, hD, hTilt⟩ := exists_openPathFlatGaussian_linearExpMoment_le
    (q := q) (by norm_num [q]) (by norm_num [q])
  let J := Real.exp (2 * D * B ^ 2)
  have hWeight : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (v n ⬝ᵥ x) ^ 2) (μ n) ∧
      (∫ x, Real.exp (v n ⬝ᵥ x) ^ 2 ∂μ n) ≤ J := by
    filter_upwards [hRadius] with n hn
    have hv : (∑ i, |v n i|) ≤ B := (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
      ((mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans (by linarith only [hB]))
    simp_rw [pow_two, ← Real.exp_add, ← two_mul]
    refine ⟨(openPathFlatGaussian_linearExpMoment (q := q) (by norm_num [q]) (by norm_num [q]) (v n) 2).1,
      (hTilt (v n) 2).trans (Real.exp_le_exp.mpr ?_)⟩
    have hPow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hv 2
    calc
      _ ≤ D * B ^ 2 * (2 : ℝ) ^ 2 / 2 := by gcongr
      _ = _ := by ring
  have hFT : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F n x) / Z n) atTop (𝓝 0) := by
    have hT₀ := (integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_endpointExp_tail_of_sublinearWidth
      m w hm hw z hScale hB hRadius 0).2
    have hTail : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, F n x) / Z n / (M n / W n)) atTop (𝓝 0) := by
      simpa only [zero_mul, Real.exp_zero, mul_one] using hT₀
    have h := hTail.mul hMW
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    exact div_mul_cancel₀ _ (hp n).ne'
  have hFI (n : ℕ) : Integrable (F n) := (integrable_scaledOpenKernelHomogeneousDensity _ _).const_mul _
  have h := tendsto_openKernelNearTwoFifths_centered_weighted_difference_of_sublinearWidth
    m w hw z hScale hB hRadius (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ zero_le_one)
    (by simpa only [mul_one] using hWeight) (by simpa only [mul_one] using Eventually.of_forall hFI)
    (by simpa only [mul_one] using hFT)
  simpa only [mul_one] using h.2

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n))) atTop (𝓝 0) :=
  tendsto_tvDist_openPinnedKernelIncrementLaw_of_centered_difference m w z
    (fun n ↦ openKernelLogSquaredWidthCenter (m n) (w n) (z n)) (fun _ ↦ Real.exp_pos _)
    (tendsto_openKernelNearTwoFifths_centered_difference_of_sublinearWidth m w hm hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ openPinnedKernelLogMassPathLaw (w n) (m n) (z n)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  let q : ℝ := 2 / 5
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  let Q (n : ℕ) := openPathFlatLinearTiltedIncrementLaw (q := q) (by norm_num [q]) (by norm_num [q]) (v n)
  let T (n : ℕ) := quadraticOpenInterpolatedPath (m n) (Real.sqrt (1 / ((m n + 1 : ℕ) : ℝ))) ∘ WithLp.toLp 2
  have hT (n : ℕ) : Measurable (T n) := (quadraticOpenInterpolatedPath (m n) _).continuous.measurable.comp
    (MeasurableEquiv.toLp 2 (Fin (m n + 1) → ℝ)).measurable
  have hv : ∀ᶠ n in atTop, (∑ i, |v n i|) ≤ (5 / 6) * B := by
    filter_upwards [hRadius] with n hn
    exact (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
      (mul_le_mul_of_nonneg_left hn (by norm_num))
  have hLim := tendsto_openPathFlatLinearTiltedPathLaw_scaledBrownian (q := q) (by norm_num [q])
    (by norm_num [q]) m hm v hv
  have hQ := hLim.congr fun n ↦ (openPathFlatLinearTiltedIncrementLaw_map_path
    (q := q) (by norm_num [q]) (by norm_num [q]) (v n)).symm
  have h := tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P Q T hT
    (tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_sublinearWidth m w hm hw z hScale hB hRadius) hQ
  have hs : quadraticRingBridgeScale q = Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) := by
    unfold quadraticRingBridgeScale q
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
    norm_num
  rw [hs] at h
  exact h

end NHBandPoisson
