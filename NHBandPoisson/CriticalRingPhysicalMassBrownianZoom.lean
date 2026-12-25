module

public import NHBandPoisson.CriticalRingLocalBrownianLaw
public import NHBandPoisson.CriticalRingWeakLimitComparison

/-! Every weak physical profile limit at positive critical aspect
ratio has the Brownian zoom law at the pinned window origin. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_ringWindow_criticalRingMassBrownianZoom_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    (h : ℕ → unitInterval) (h₀ : ∀ n, 0 < (h n:ℝ)) (h₁ : ∀ n, (h n:ℝ) < 1)
    (hT : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ R.map (fun f ↦ (f,criticalRingMassZoomPath (h n) f))) atTop
      (𝓝 ((R.prod criticalRingLocalBrownianLaw).map (criticalRingMassBrownianZoomReadout (Real.sqrt ρ)))) := by
  obtain ⟨_,_,hAC,_,_⟩ := exists_comparison_ringWindowScaledMassProbability_of_weakLimit
    m k hk hK hWidth hρ.le hRatio r hr hr' hRadius left U hU hSub hCount hWeak
  exact tendsto_criticalRingMassBrownianZoom_of_ac (Real.sqrt ρ) h h₀ h₁ hT hAC

end NHBandPoisson
