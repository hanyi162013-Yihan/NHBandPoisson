module

public import NHBandPoisson.OpenKernelNearTwoFifthsWeightedReadout
public import NHBandPoisson.OpenPathVaryingTiltBoundaryWeight

/-! Gaussian boundary-weight integrals vanish under both tilts. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem eventually_openKernelBoundaryTilt_tiltedBoundaryWeight_control
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (z : ℕ → ℂ)
    (hp₀ : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (_hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
    let χ (n : ℕ) := openPathTiltedBoundaryWeight (n := m n) (W n) (T n) t
    let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (v n ⬝ᵥ x) * χ n x
    (∀ᶠ n in atTop, Integrable (fun x ↦ ψ n x ^ 2) (μ n) ∧
      (∫ x, ψ n x ^ 2 ∂μ n) ≤ 1) ∧
    Tendsto (fun n ↦ ∫ x, χ n x
      ∂(openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n) :
        Measure (Fin (m n + 1) → ℝ))) atTop (𝓝 0) := by
  intro W v μ χ ψ
  let r : ℝ := 2 / 5
  have hr : 0 ≤ r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  let a (n : ℕ) := ((5 * ‖z n‖ ^ 2 - 2) / 12) * Real.sqrt (W n)
  let G (n : ℕ) := openPathFlatLinearTiltedWeight r (v n)
  let g (n : ℕ) := openPathFlatGaussianWeight (n := m n) r
  let Z (n : ℕ) := ∫ x, g n x
  have hWp (n : ℕ) : 0 < W n := by unfold W; positivity
  have hv : ∀ᶠ n in atTop, (∑ i, |(a n • openPathBoundaryDifference (m n)) i|) ≤ (5 / 6) * B := by
    filter_upwards [hRadius] with n hn
    exact (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  obtain ⟨hψI, hψ₂⟩ :=
    tendsto_openPathFlatGaussian_varyingTilt_boundaryWeight_sq m hm W T hWp hT hp₀ a t hv
  have hχ (n : ℕ) : Measurable (χ n) := measurable_openPathTiltedBoundaryWeight _ _ _ _
  have hχ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ χ n x := openPathTiltedBoundaryWeight_nonneg _ _ _ _
  have hψ (n : ℕ) : Measurable (ψ n) :=
    (show Measurable (fun x ↦ Real.exp (v n ⬝ᵥ x)) from by unfold dotProduct; fun_prop).mul (hχ n)
  have hψ₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 ≤ ψ n x := mul_nonneg (Real.exp_pos _).le (hχ₀ n x)
  have hJ : ∀ᶠ n in atTop, Integrable (fun x ↦ ψ n x ^ 2) (μ n) ∧
      (∫ x, ψ n x ^ 2 ∂μ n) ≤ 1 :=
    (hψ₂.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hn ↦ ⟨hψI n, hn.le⟩
  have hG : Tendsto (fun n ↦ ∫ x, χ n x
      ∂(openPathFlatLinearTiltedIncrementLaw hr hr' (v n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hψ₂
    rw [Real.sqrt_zero] at h
    refine squeeze_zero (fun _ ↦ integral_nonneg (fun _ ↦ hχ₀ _ _)) (fun n ↦ ?_) h
    have hZI : Integrable (g n) := integrable_openPathFlatGaussianWeight hr hr' _
    have hZM : Measurable (g n) := measurable_openPathFlatGaussianWeight r _
    have hZ : 0 < Z n := integral_pos_of_measurable_pos volume hZM hZI (fun _ ↦ Real.exp_pos _)
    have hGZ : Z n ≤ ∫ x, G n x := by
      rw [show (∫ x, G n x) = _ from (openPathFlatLinearTiltedWeight_integral_eq hr hr' (v n)).2]
      have hP := (posDef_openPathFlatPrecision hr hr' (m n)).inv.posSemidef.dotProduct_mulVec_nonneg (v n)
      exact le_mul_of_one_le_right hZ.le (Real.one_le_exp (div_nonneg (by simpa only [star_trivial] using hP) (by norm_num)))
    have hG' := (openPathFlatGaussian_weighted_setIntegral_le hr hr' MeasurableSet.univ
      (hψ n) (hψ₀ n) (hψI n)).2
    let _ : IsProbabilityMeasure (μ n) := by
      unfold μ
      rw [openPathFlatQuadraticIncrementLaw]
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    rw [setIntegral_univ, show (μ n).real Set.univ = 1 by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one], Real.sqrt_one, one_mul,
      show (fun x ↦ g n x * ψ n x) = fun x ↦ G n x * χ n x from funext fun _ ↦ (mul_assoc _ _ _).symm] at hG'
    rw [openPathFlatLinearTiltedIncrementLaw, integral_normalizedPositiveDensityLaw_eq_div]
    exact (div_le_div_of_nonneg_left (integral_nonneg fun x ↦
      mul_nonneg (openPathFlatLinearTiltedWeight_pos r (v n) x).le (hχ₀ n x)) hZ hGZ).trans hG'
  exact ⟨hJ, hG⟩

end NHBandPoisson
