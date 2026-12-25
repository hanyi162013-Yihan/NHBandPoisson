module

public import NHBandPoisson.OpenKernelTwoFifthsSignedEndpointReadout
public import NHBandPoisson.EndpointMeanFromExponentialDeficit

/-! Near flatness the actual endpoint log-mass ratio has a positive
mean with first-order coefficient five fourths. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_actualOpenKernelEndpointLogRatio_div_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (hLower : Tendsto (fun n ↦ (((w n + 2 : ℕ) : ℝ) ^ (1 / 5 : ℝ)) / ((m n + 1 : ℕ) : ℝ))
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
  have hTilt (t : ℝ) := tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths
    m w hm hw z hz hScale hLower t
  have h := tendsto_endpointMean_of_exponentialDeficits P S hS p hp (fun t ↦ (hTilt t).1) (fun t ↦ (hTilt t).2)
  refine h.congr fun n ↦ ?_
  have he := integral_openPinnedKernelEndpointLogRatio_readout (w n) (m n) (z n) measurable_id
  simpa only [id_eq] using congrArg (fun v : ℝ ↦ v / p n) he.symm

end NHBandPoisson
