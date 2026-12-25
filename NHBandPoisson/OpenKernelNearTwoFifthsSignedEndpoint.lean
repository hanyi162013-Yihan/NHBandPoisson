module

public import NHBandPoisson.OpenKernelNearTwoFifthsBoundaryLogExpansion
public import NHBandPoisson.OpenKernelNearTwoFifthsBoundaryAverage
public import NHBandPoisson.OpenKernelCenteredEndpointTranslation

/-! The signed endpoint expansion of the actual kernel is stable at
inverse square-root changes in the squared radius. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (-t * scaledOpenPathEndpoint (W n) x))
      (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
    Tendsto (fun n ↦ (1 - ∫ x, Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := by
  intro W
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let T (n : ℕ) := openPathTenthRootCutoff (W n)
  let c (n : ℕ) := openKernelNearTwoFifthsThreeFifthsCenter (m := m n) (w n) (z n)
  let f (n : ℕ) := scaledOpenKernelHomogeneousDensity (n := m n) (w n) (z n)
  let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let A (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (-t * S n x)
  let Ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (|t| * ((Real.sqrt (W n))⁻¹ * ∑ i, |x i|))
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (zero_lt_one.trans_le (hW n))
  have hT (n : ℕ) : 0 ≤ T n := zero_le_one.trans (one_le_openPathTenthRootCutoff (hW n))
  have hc (n : ℕ) : 0 < c n := Real.exp_pos _
  have hZ (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos volume
    (measurable_openPathFlatGaussianWeight _ _)
    (integrable_openPathFlatGaussianWeight (by norm_num) (by norm_num) _) (fun _ ↦ Real.exp_pos _)
  have hf₀ (n : ℕ) (x : Fin (m n + 1) → ℝ) : 0 < f n x := scaledOpenKernelHomogeneousDensity_pos _ _ _
  have hA (n : ℕ) (x : Fin (m n + 1) → ℝ) : A n x ≤ Ψ n x := by
    apply Real.exp_le_exp.mpr
    refine (le_abs_self (-t * S n x)).trans ?_
    rw [abs_mul, abs_neg]
    unfold S scaledOpenPathEndpoint
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (abs_nonneg _)
  obtain ⟨hClose, hGauge⟩ := tendsto_openKernelNearTwoFifths_centered_difference_and_gauge m w hw z hScale hB hRadius
  obtain ⟨hΨI, hΨTail⟩ :=
    integrable_tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_weighted_tail_of_threeFifthsWidth
      m w hw z hScale hB hRadius |t| (abs_nonneg _) c (fun n ↦ (hc n).le) hGauge
  have hEI : ∀ᶠ n in atTop, Integrable (fun x ↦ f n x * A n x) := by
    filter_upwards [hΨI] with n hn
    have hAM : Measurable (A n) := by unfold A S scaledOpenPathEndpoint; fun_prop
    refine hn.mono' ((measurable_scaledOpenKernelHomogeneousDensity _ _).mul hAM).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ n x).le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (hA n x) (hf₀ n x).le
  have hET : Tendsto (fun n ↦ (∫ x in (openPathIncrementCube (m n) (T n))ᶜ, c n * (f n x * A n x)) /
      Z n / p n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (div_nonneg (integral_nonneg fun x ↦
      mul_nonneg (hc n).le (mul_nonneg (hf₀ n x).le (Real.exp_pos _).le)) (hZ n).le) (hp n).le) ?_ hΨTail
    filter_upwards [hEI, hΨI] with n hEn hΨn
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (setIntegral_mono_on (hEn.const_mul (c n)).integrableOn (hΨn.const_mul (c n)).integrableOn
        (measurableSet_openPathIncrementCube (m n) (T n)).compl fun x _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA n x) (hf₀ n x).le) (hc n).le)
      (hZ n).le) (hp n).le
  exact tendsto_scaledOpenPinnedKernel_endpointExpDeficit_of_centeredTranslation m w z T c t
    hT hc (tendsto_length_div_width_of_threeFifthsWidth m W hW hScale) hClose
    (tendsto_scaledOpenKernelHomogeneousDensity_nearTwoFifths_centered_tail_of_threeFifthsWidth
      m w hw z hScale hB hRadius c (fun n ↦ (hc n).le) hGauge)
    ⟨hEI, hET⟩
    (tendsto_integral_openPinnedKernel_nearTwoFifths_tiltedBoundaryWeight m w hm hw z hScale hB hRadius (-t))
    (exists_openKernelNearTwoFifths_boundaryLogExpansion m w hm hw z hScale hB hRadius t)

theorem tendsto_actualOpenKernel_endpointExpDeficit_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    Tendsto (fun n ↦ (1 - ∫ A, Real.exp (-t * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A)
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) :=
  (tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_nearTwoFifths_of_threeFifthsWidth
    m w hm hw z hScale hB hRadius t).2.congr fun n ↦ by rw [integral_openPinnedKernelEndpointLogRatio_exp_eq]

theorem tendsto_actualOpenKernel_endpointThreeQuartersDeficit_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ (1 - ∫ A, Real.exp (-(3 / 4) * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A)
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 (15 / 64)) := by
  have h := tendsto_actualOpenKernel_endpointExpDeficit_nearTwoFifths_of_threeFifthsWidth
    m w hm hw z hScale hB hRadius (3 / 4)
  rwa [show (5 / 4 : ℝ) * ((3 / 4) - (3 / 4) ^ 2) = 15 / 64 by norm_num] at h

theorem tendsto_integral_actualOpenKernelEndpointLogRatio_div_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B) :
    Tendsto (fun n ↦ (∫ A, openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 (5 / 4)) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  have hp (n : ℕ) : 0 < p n := by unfold p W; positivity
  have hS (n : ℕ) : Measurable (S n) := by unfold S scaledOpenPathEndpoint; fun_prop
  have hTilt (t : ℝ) := tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_nearTwoFifths_of_threeFifthsWidth
    m w hm hw z hScale hB hRadius t
  have h := tendsto_endpointMean_of_exponentialDeficits P S hS p hp (fun t ↦ (hTilt t).1) (fun t ↦ (hTilt t).2)
  refine h.congr fun n ↦ ?_
  have he := integral_openPinnedKernelEndpointLogRatio_readout (w n) (m n) (z n) measurable_id
  simpa only [id_eq] using congrArg (fun v : ℝ ↦ v / p n) he.symm

end NHBandPoisson
