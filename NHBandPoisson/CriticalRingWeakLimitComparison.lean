module

public import NHBandPoisson.CriticalRingExpectedMassProfileLimit

/-! A supplied weak limit inherits the comparison with the reference
bridge from any further convergent subsequence. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_comparison_ringWindowScaledMassProbability_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) :
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath (Real.sqrt ρ))
    ∃ C > (0:ℝ), (R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ)) ∧
      (Q : Measure C(unitInterval, ℝ)) ≪ (R : Measure C(unitInterval, ℝ)) ∧
      ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
        (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real S) ∧
        (Q : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((R : Measure C(unitInterval, ℝ)).real S) := by
  obtain ⟨C,hC,h⟩ := exists_comparison_ringWindowScaledMassProbability_subsequences
    m k hk hK hWidth hρ hRatio r hr hr' hRadius U hU hSub hCount
  obtain ⟨φ,hφ,S,hS,hAC,hAC',hComp⟩ := h left id strictMono_id
  have he : R = S := tendsto_nhds_unique (hWeak.comp hφ.tendsto_atTop) hS
  exact ⟨C,hC,he.symm ▸ hAC,he.symm ▸ hAC',he.symm ▸ hComp⟩

end NHBandPoisson
