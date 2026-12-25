module

public import NHBandPoisson.OpenKernelTwoFifthsSignedEndpointMoment

/-! The signed endpoint expansion reads directly on the
last-to-first block-mass ratio of the actual matrix. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem integral_openPinnedKernelEndpointLogRatio_readout (k n : ℕ) (z : ℂ)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    (∫ A, ψ (openPinnedKernelEndpointLogRatio k n z A) ∂openMatrixLaw (k + 2) (n + 2)) =
      ∫ x, ψ (scaledOpenPathEndpoint ((k + 2 : ℕ) : ℝ) x)
        ∂(scaledOpenPinnedKernelIncrementLaw k n z : Measure (Fin (n + 1) → ℝ)) := by
  let W : ℝ := (k + 2 : ℕ)
  let M : ℝ := (n + 1 : ℕ)
  let s := Real.sqrt (M / W)
  let g (v : ℝ) := ψ (s * v)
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
  have hg : Measurable g := hψ.comp (measurable_const.mul measurable_id)
  have h := integral_scaledOpenPinnedKernelEndpoint_readout k n z hg
  calc
    _ = ∫ A, g (scaledOpenPinnedKernelEndpoint k n z A) ∂openMatrixLaw (k + 2) (n + 2) := by
      apply integral_congr_ae
      refine ae_of_all _ fun A ↦ ?_
      change _ = ψ (s * (Real.sqrt (W / M) * openPinnedKernelEndpointLogRatio k n z A))
      rw [← mul_assoc s, hS₁, one_mul]
    _ = _ := h.trans (integral_congr_ae (ae_of_all _ fun x ↦ by
      change ψ (s * (Real.sqrt (1 / M) * ∑ j, x j)) =
        ψ ((Real.sqrt W)⁻¹ * ∑ j, x j)
      rw [← mul_assoc s, hS₂]))

theorem integral_openPinnedKernelEndpointLogRatio_exp_eq (k n : ℕ) (z : ℂ) (t : ℝ) :
    (∫ A, Real.exp (-t * openPinnedKernelEndpointLogRatio k n z A)
        ∂openMatrixLaw (k + 2) (n + 2)) =
      ∫ x, Real.exp (-t * scaledOpenPathEndpoint ((k + 2 : ℕ) : ℝ) x)
        ∂(scaledOpenPinnedKernelIncrementLaw k n z : Measure (Fin (n + 1) → ℝ)) :=
  integral_openPinnedKernelEndpointLogRatio_readout k n z (ψ := fun u ↦ Real.exp (-t * u)) (by fun_prop)

theorem tendsto_actualOpenKernel_endpointExpDeficit_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (hLower : Tendsto (fun n ↦ (((w n + 2 : ℕ) : ℝ) ^ (1 / 5 : ℝ)) / ((m n + 1 : ℕ) : ℝ))
      atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ (1 - ∫ A, Real.exp (-t * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A)
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := by
  refine (tendsto_scaledOpenPinnedKernel_endpointExpDeficit_twoFifths m w hm hw z hz hScale hLower t).congr ?_
  intro n
  rw [integral_openPinnedKernelEndpointLogRatio_exp_eq]

theorem tendsto_actualOpenKernel_endpointThreeQuartersDeficit_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (hLower : Tendsto (fun n ↦ (((w n + 2 : ℕ) : ℝ) ^ (1 / 5 : ℝ)) / ((m n + 1 : ℕ) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 - ∫ A, Real.exp (-(3 / 4) * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A)
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 (15 / 64)) := by
  have h := tendsto_actualOpenKernel_endpointExpDeficit_twoFifths m w hm hw z hz hScale hLower (3 / 4)
  rwa [show (5 / 4 : ℝ) * ((3 / 4) - (3 / 4) ^ 2) = 15 / 64 by norm_num] at h

end NHBandPoisson
