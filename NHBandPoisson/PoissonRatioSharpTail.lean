module

public import NHBandPoisson.PoissonRatioSharp
public import NHBandPoisson.PoissonRatioSharpTailReduction

/-! Uniform two-sided tails and a law of large numbers for the log mass
ratio in Section 4.1. The block indices and bulk center may vary. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

/-- Chernoff bound with a uniform additive tolerance in the exponent
and an arbitrary additional displacement. -/
theorem poisson_ratio_sharp_tail {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ a ∈ Ioc (0:ℝ) 1, ∀ t : ℝ,
      let τ := poissonColumnTime i j z
      (openMatrixLaw W n).real {X | a*τ+t ≤ |openColumnLogRatio i j z X - τ/2|} ≤
        C * Real.exp (-(a^2/2-ε)*τ - a*t) :=
  (poisson_ratio_sharp_mgf hδ hδ').tail hε

/-- The Gaussian exponent a²/2 at a fixed fractional deviation. -/
theorem poisson_ratio_sharp_deviation {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ a ∈ Ioc (0:ℝ) 1,
      let τ := poissonColumnTime i j z
      (openMatrixLaw W n).real {X | a*τ ≤ |openColumnLogRatio i j z X - τ/2|} ≤
        C * Real.exp (-(a^2/2-ε)*τ) := by
  obtain ⟨C,hC,h⟩ := poisson_ratio_sharp_tail hδ hδ' hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W hW n hn hn' z hz i j a ha
  simpa only [add_zero,mul_zero,sub_zero] using hW n hn hn' z hz i j a ha 0

/-- Convergence in probability of S/τ to 1/2 along varying matrix laws.
The condition d/W → ∞ ensures τ is eventually positive. -/
theorem poisson_ratio_sharp_in_probability {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {α : Type*} {l : Filter α} {W n : α → ℕ} {z : α → ℂ}
    (i : ∀ k, Site (W k) (n k)) (j : ∀ k, Fin (n k))
    (hW : Tendsto W l atTop) (hn : ∀ᶠ k in l, 2 ≤ n k ∧ n k ≤ (W k)^2)
    (hz : ∀ᶠ k in l, z k ∈ bulk δ)
    (hd : Tendsto (fun k ↦ (openBlockDistance (i k).1 (j k):ℝ)/(W k)) l atTop) :
    ∀ b > 0, Tendsto (fun k ↦ (openMatrixLaw (W k) (n k)).real
      {X | b ≤ |openColumnLogRatio (i k) (j k) (z k) X /
        poissonColumnTime (i k) (j k) (z k) - 1/2|}) l (𝓝 0) :=
  (poisson_ratio_sharp_mgf hδ hδ').in_probability hδ i j hW hn hz hd

end NHBandPoisson
