module

public import NHBandPoisson.OpenKernelTwoFifthsCompensatedSignedMoment
public import NHBandPoisson.OpenKernelTwoFifthsMomentReadout
public import NHBandPoisson.OpenKernelTwoFifthsSignedMomentTransfer

/-! The actual kernel has the signed exponential endpoint expansion
in the window where both bulk and boundary translation errors vanish. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (hLower : Tendsto (fun n ↦ (((w n + 2 : ℕ) : ℝ) ^ (1 / 5 : ℝ)) / ((m n + 1 : ℕ) : ℝ))
      atTop (𝓝 0)) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (-t * scaledOpenPathEndpoint (W n) x))
      (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
    Tendsto (fun n ↦ (1 - ∫ x, Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) :=
  tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths_of_clipped m w hw z hz hScale t
    (tendsto_openKernelTwoFifths_compensated_endpointExpDeficit m w hm hw z hz hScale hLower t)

theorem tendsto_scaledOpenPinnedKernel_endpointExpDeficit_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (hLower : Tendsto (fun n ↦ (((w n + 2 : ℕ) : ℝ) ^ (1 / 5 : ℝ)) / ((m n + 1 : ℕ) : ℝ))
      atTop (𝓝 0)) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    Tendsto (fun n ↦ (1 - ∫ x, Real.exp (-t * scaledOpenPathEndpoint (W n) x)
      ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) /
        (((m n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) :=
  (tendsto_scaledOpenPinnedKernel_endpointExpDeficit_integrable_twoFifths m w hm hw z hz hScale hLower t).2

end NHBandPoisson
