module

public import NHBandPoisson.OpenKernelTwoFifthsSqrtWidth
public import NHBandPoisson.OpenKernelTwoFifthsEvenMomentReadout
public import NHBandPoisson.OpenPathCompensatedSqrtWidthCoshMoment

/-! The even exponential expansion for the actual endpoint log-mass ratio
in the square-root width window. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    Tendsto (fun n ↦ (∫ x, Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 (5 * t ^ 2 / 4)) := by
  intro W
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hLip (n : ℕ) (y : Fin (m n + 1) → ℝ) : |H n y - H n 0| ≤ 76516 * ∑ i, |y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_zero_le _ _ y
  obtain ⟨hRatio, hClipped⟩ := tendsto_openKernelTwoFifths_density_comparison_of_sqrtWidth m w hw z hz hScale
  have hNorm := (tendsto_openKernelTwoFifths_normalizers_of_density_comparison m w hw z hz hRatio hClipped).2.1
  have hD := tendsto_integral_openPathCompensatedDensity_mul_cosh_sub_one_of_sqrtWidth (q := 2 / 5) (r := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 76516)
    m hm W hW hWidth hScale hRatio H hH hLip t
  rw [show (t ^ 2 / 2) * (3 / (2 * (1 - (2 : ℝ) / 5))) = 5 * t ^ 2 / 4 by norm_num; ring] at hD
  exact tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths_of_compensated_moment
    m w hw z hz hRatio t hD hNorm

theorem tendsto_integral_actualOpenKernelEndpoint_cosh_sub_one_twoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ (∫ A, Real.cosh (t * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A) - 1
        ∂openMatrixLaw (w n + 2) (m n + 2)) / (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)))
      atTop (𝓝 (5 * t ^ 2 / 4)) := by
  refine (tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths_of_sqrtWidth m w hm hw z hz hScale t).congr fun n ↦ ?_
  rw [integral_openPinnedKernelEndpointLogRatio_cosh_eq]

end NHBandPoisson
