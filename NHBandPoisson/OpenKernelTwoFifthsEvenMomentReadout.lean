module

public import NHBandPoisson.OpenKernelTwoFifthsEvenEndpointMoment
public import NHBandPoisson.OpenKernelTwoFifthsMomentReadout

/-! The even exponential expansion for the actual, unscaled endpoint
logarithm of the block-mass ratio. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem integral_openPinnedKernelEndpointLogRatio_cosh_eq (k n : ℕ) (z : ℂ) (t : ℝ) :
    (∫ A, Real.cosh (t * openPinnedKernelEndpointLogRatio k n z A) - 1
        ∂openMatrixLaw (k + 2) (n + 2)) =
      ∫ x, Real.cosh (t * scaledOpenPathEndpoint ((k + 2 : ℕ) : ℝ) x) - 1
        ∂(scaledOpenPinnedKernelIncrementLaw k n z : Measure (Fin (n + 1) → ℝ)) := by
  let W : ℝ := (k + 2 : ℕ)
  let M : ℝ := (n + 1 : ℕ)
  let s := Real.sqrt (M / W)
  let g (v : ℝ) := Real.cosh (t * (s * v)) - 1
  have hW : 0 < W := by unfold W; positivity
  have hM : 0 < M := by unfold M; positivity
  have hS₁ : s * Real.sqrt (W / M) = 1 := by
    unfold s
    rw [← Real.sqrt_mul (div_nonneg hM.le hW.le),
      show M / W * (W / M) = 1 by field_simp [hM.ne', hW.ne'], Real.sqrt_one]
  have hS₂ : s * Real.sqrt (1 / M) = (Real.sqrt W)⁻¹ := by
    unfold s
    rw [← Real.sqrt_mul (div_nonneg hM.le hW.le),
      show M / W * (1 / M) = W⁻¹ by field_simp [hM.ne', hW.ne'], Real.sqrt_inv]
  have hg : Measurable g := by unfold g; fun_prop
  have h := integral_scaledOpenPinnedKernelEndpoint_readout k n z hg
  calc
    _ = ∫ A, g (scaledOpenPinnedKernelEndpoint k n z A) ∂openMatrixLaw (k + 2) (n + 2) := by
      apply integral_congr_ae
      refine ae_of_all _ fun A ↦ ?_
      change _ = Real.cosh (t * (s * (Real.sqrt (W / M) * openPinnedKernelEndpointLogRatio k n z A))) - 1
      rw [← mul_assoc s, hS₁, one_mul]
    _ = _ := h.trans (integral_congr_ae (ae_of_all _ fun x ↦ by
      change Real.cosh (t * (s * (Real.sqrt (1 / M) * ∑ j, x j))) - 1 =
        Real.cosh (t * ((Real.sqrt W)⁻¹ * ∑ j, x j)) - 1
      rw [← mul_assoc s, hS₂]))

theorem tendsto_integral_actualOpenKernelEndpoint_cosh_sub_one_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log ((w n + 2 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ (∫ A, Real.cosh (t * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A) - 1
        ∂openMatrixLaw (w n + 2) (m n + 2)) / (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)))
      atTop (𝓝 (5 * t ^ 2 / 4)) := by
  refine (tendsto_integral_scaledOpenPinnedKernel_cosh_sub_one_twoFifths m w hm hw z hz hScale t).congr fun n ↦ ?_
  rw [integral_openPinnedKernelEndpointLogRatio_cosh_eq]

end NHBandPoisson
