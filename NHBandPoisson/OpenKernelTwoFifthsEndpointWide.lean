module

public import NHBandPoisson.OpenKernelTwoFifthsEndpointMean

/-! The actual matrix endpoint retains its signed first-order moments
throughout the three-fifths width range. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (-t * scaledOpenPathEndpoint (W n) x))
      (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
    Tendsto (fun n ↦ (1 - ∫ x, Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) :=
  tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths_of_clipped m w hw z hz hScale t
    (tendsto_openKernelTwoFifths_compensated_endpointExpDeficit_of_threeFifthsWidth m w hm hw z hz hScale t)

theorem tendsto_actualOpenKernel_endpointExpDeficit_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ (1 - ∫ A, Real.exp (-t * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A)
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) := by
  refine (tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths_of_threeFifthsWidth
    m w hm hw z hz hScale t).2.congr ?_
  intro n
  rw [integral_openPinnedKernelEndpointLogRatio_exp_eq]

theorem tendsto_actualOpenKernel_endpointThreeQuartersDeficit_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 - ∫ A, Real.exp (-(3 / 4) * openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A)
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 (15 / 64)) := by
  have h := tendsto_actualOpenKernel_endpointExpDeficit_twoFifths_of_threeFifthsWidth m w hm hw z hz hScale (3 / 4)
  rwa [show (5 / 4 : ℝ) * ((3 / 4) - (3 / 4) ^ 2) = 15 / 64 by norm_num] at h

theorem tendsto_integral_actualOpenKernelEndpointLogRatio_div_twoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ A, openPinnedKernelEndpointLogRatio (w n) (m n) (z n) A
      ∂openMatrixLaw (w n + 2) (m n + 2)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 (5 / 4)) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
  let S (n : ℕ) := scaledOpenPathEndpoint (n := m n) (W n)
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  have hp (n : ℕ) : 0 < p n := by unfold p W; positivity
  have hS (n : ℕ) : Measurable (S n) := by unfold S scaledOpenPathEndpoint; fun_prop
  have hTilt (t : ℝ) := tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths_of_threeFifthsWidth
    m w hm hw z hz hScale t
  have h := tendsto_endpointMean_of_exponentialDeficits P S hS p hp (fun t ↦ (hTilt t).1) (fun t ↦ (hTilt t).2)
  refine h.congr fun n ↦ ?_
  have he := integral_openPinnedKernelEndpointLogRatio_readout (w n) (m n) (z n) measurable_id
  simpa only [id_eq] using congrArg (fun v : ℝ ↦ v / p n) he.symm

end NHBandPoisson
