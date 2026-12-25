module

public import NHBandPoisson.OpenKernelNearTwoFifthsWeightedComparison

/-! Centering the clipped spectral energy extends the varying-radius
Gaussian and path limits to the three-fifths width window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_of_centered_difference
    (m w : ℕ → ℕ) (z : ℕ → ℂ) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hL :
      let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
      let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
      let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenKernelHomogeneousDensity (w n) (z n) x
      let G (n : ℕ) := openPathFlatLinearTiltedWeight (2 / 5) (v n)
      let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
      Tendsto (fun n ↦ (∫ x, |F n x - G n x|) / Z n) atTop (𝓝 0)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n))) atTop (𝓝 0) := by
  intro W v
  let q : ℝ := 2 / 5
  have hq₀ : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
  let F (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * f n x
  let G (n : ℕ) := openPathFlatLinearTiltedWeight q (v n)
  let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight q x
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ (by
    simpa only [mul_zero] using hL.const_mul (2 : ℝ))
  filter_upwards [] with n
  have hfI : Integrable (f n) := integrable_scaledOpenKernelHomogeneousDensity _ _
  have hfM : Measurable (f n) := measurable_scaledOpenKernelHomogeneousDensity _ _
  have hf₀ (x : Fin (m n + 1) → ℝ) : 0 < f n x := scaledOpenKernelHomogeneousDensity_pos _ _ x
  have hZ : 0 < Z n := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight q (m n))
    (integrable_openPathFlatGaussianWeight hq₀ hq₁ (m n)) (fun _ ↦ Real.exp_pos _)
  have hGZ : Z n ≤ ∫ x, G n x := by
    rw [show (∫ x, G n x) = _ from (openPathFlatLinearTiltedWeight_integral_eq hq₀ hq₁ (v n)).2]
    have h := (posDef_openPathFlatPrecision hq₀ hq₁ (m n)).inv.posSemidef.dotProduct_mulVec_nonneg (v n)
    have hb : 0 ≤ v n ⬝ᵥ (openPathFlatPrecision q (m n))⁻¹ *ᵥ v n := by simpa only [star_trivial] using h
    exact le_mul_of_one_le_right hZ.le (Real.one_le_exp (div_nonneg hb (by norm_num)))
  unfold scaledOpenPinnedKernelIncrementLaw openPathFlatLinearTiltedIncrementLaw
  rw [openPinnedKernelIncrementLaw_map_sqrtWidth_eq_homogeneous,
    ← normalizedPositiveDensityLaw_const_mul volume hfM hfI hf₀ (hc n)]
  have hTV := tvDist_normalizedPositiveDensityLaw_le volume (hfM.const_mul (c n))
    (measurable_openPathFlatLinearTiltedWeight q (v n)) (hfI.const_mul (c n))
    (integrable_openPathFlatLinearTiltedWeight hq₀ hq₁ (v n))
    (fun x ↦ mul_pos (hc n) (hf₀ x)) (openPathFlatLinearTiltedWeight_pos q (v n))
  refine hTV.trans ?_
  change 2 * (∫ x, |F n x - G n x|) / (∫ x, G n x) ≤ 2 * ((∫ x, |F n x - G n x|) / Z n)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _))
    hZ hGZ

theorem tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ))
     ) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    Tendsto (fun n ↦ tvDist (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))
      (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n))) atTop (𝓝 0) := by
  exact tendsto_tvDist_openPinnedKernelIncrementLaw_of_centered_difference m w z
    (fun n ↦ openKernelNearTwoFifthsThreeFifthsCenter (m := m n) (w n) (z n))
    (fun _ ↦ Real.exp_pos _)
    (tendsto_openKernelNearTwoFifths_centered_difference m w hw z hScale hB hRadius)

theorem tendsto_openPinnedKernelLogMassPathLaw_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ))
     ) atTop (𝓝 0))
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
    (tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_threeFifthsWidth m w hw z hScale hB hRadius) hQ
  have hs : quadraticRingBridgeScale q = Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) := by
    unfold quadraticRingBridgeScale q
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
    norm_num
  rw [hs] at h
  exact h

end NHBandPoisson
