module

public import NHBandPoisson.OpenKernelTwoFifthsCompensatedSignedMomentWide

/-! The signed endpoint exponential moment of the clipped kernel
comes from the covariant translation and the averaged prefactor drift. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

set_option linter.unusedVariables false in
theorem tendsto_openKernelTwoFifths_compensated_endpointExpDeficit
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    (hLower : Tendsto (fun n ↦ (((w n + 2 : ℕ) : ℝ) ^ (1 / 5 : ℝ)) / ((m n + 1 : ℕ) : ℝ))
      atTop (𝓝 0)) (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let c (n : ℕ) := openKernelThreeFifthsCenter (n := m n) (w n) (z n)
    let D (n : ℕ) (x : Fin (m n + 1) → ℝ) := c n * scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) (W n)
      (openKernelWideClippedLogPrefactor (w n) (z n)) x
    let E (n : ℕ) (x : Fin (m n + 1) → ℝ) := D n x * Real.exp (-t * scaledOpenPathEndpoint (W n) x)
    let Z (n : ℕ) := ∫ x : Fin (m n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x
    let p (n : ℕ) : ℝ := ((m n + 1 : ℕ) : ℝ) / W n
    (∀ᶠ n in atTop, Integrable (D n) ∧ Integrable (E n)) ∧
      Tendsto (fun n ↦ ((∫ x, D n x) - ∫ x, E n x) / Z n / p n) atTop (𝓝 ((5 / 4) * (t - t ^ 2))) :=
  tendsto_openKernelTwoFifths_compensated_endpointExpDeficit_of_threeFifthsWidth m w hm hw z hz hScale t

end NHBandPoisson
