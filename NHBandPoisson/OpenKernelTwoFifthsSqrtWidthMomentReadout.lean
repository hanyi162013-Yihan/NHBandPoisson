module

public import NHBandPoisson.OpenKernelTwoFifthsSqrtWidth
public import NHBandPoisson.OpenKernelTwoFifthsMomentReadout
public import NHBandPoisson.OpenPathCompensatedSqrtWidthSecondMoment

/-! The endpoint second moment of the row-deleted kernel in the
square-root width window. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, openPathScaledEndpointSquare x
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
      atTop (𝓝 (5 / 2)) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let H (n : ℕ) := openKernelWideClippedLogPrefactor (n := m n) (w n) (z n)
  have hW (n : ℕ) : 1 ≤ W n := by unfold W; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (w n)]
  have hWidth : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (w n) 2) hw)
  have hH (n : ℕ) : Measurable (H n) := measurable_openKernelWideClippedLogPrefactor _ _
  have hLip (n : ℕ) (y : Fin (m n + 1) → ℝ) : |H n y - H n 0| ≤ 76516 * ∑ i, |y i| :=
    abs_openKernelWideClippedLogPrefactor_sub_zero_le _ _ y
  obtain ⟨hRatio, hClipped⟩ := tendsto_openKernelTwoFifths_density_comparison_of_sqrtWidth m w hw z hz hScale
  have hNorm := (tendsto_openKernelTwoFifths_normalizers_of_density_comparison m w hw z hz hRatio hClipped).2.1
  have hD := tendsto_integral_openPathCompensatedDensity_mul_endpointSquare_of_sqrtWidth (q := 2 / 5) (r := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 76516)
    m hm W hW hWidth hScale H hH hLip
  exact tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths_of_compensated_moment
    m w hw z hz hRatio hD hNorm

theorem tendsto_integral_actualOpenKernelEndpointLogRatio_sq_twoFifths_of_sqrtWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / Real.sqrt ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ A, (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n) A) ^ 2
      ∂openMatrixLaw (w n + 2) (m n + 2)) atTop (𝓝 (5 / 2)) :=
  (tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths_of_sqrtWidth m w hm hw z hz hScale).congr
    (fun n ↦ (integral_scaledOpenPinnedKernelEndpoint_sq_eq (w n) (m n) (z n)).symm)

end NHBandPoisson
