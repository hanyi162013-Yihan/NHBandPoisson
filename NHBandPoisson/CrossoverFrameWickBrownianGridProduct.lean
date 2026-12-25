module

public import NHBandPoisson.CrossoverChannelIidBrownianGridLaw
public import NHBandPoisson.CrossoverFrameWickOpenGridProduct

/-! The Gaussian Wick score is independent in the limit of the
explicit family of Brownian open path evaluations. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)

theorem exists_tendsto_crossoverFrameWick_brownianOpenGrid_productLaw (k : ℕ)
    {r : ℕ} (t : Fin (r+1) → unitInterval) (ht : StrictMono t) (h₀t : t 0=0) (h₁t : t (Fin.last r)=1)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let L n := l n+1
    let μ n := crossoverChannelGaussianProbability K[k] (L n)
    let X n := crossoverNormalizedFrameWickSum (k := k) (L := L n) (q n)
      (crossoverScalarARWeight (q n) (L n)) (L n)
    let Z n := crossoverChannelIidOpenGrid (I := K[k]) (l n) t
    ∃ σ : ℝ≥0,
      Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x,Z n x))) atTop
        (𝓝 ((zeroMeanGaussianLaw σ).prod (crossoverUnitBrownianOpenGridProductLaw K[k] t))) := by
  intro L μ X Z
  obtain ⟨σ,Q,h,hQ⟩ := exists_tendsto_crossoverFrameWick_iidOpenGrid_productLaw k t ht h₀t h₁t
    hδ hδ' h₀ h₀' q hq hBulk l hl
  have hB : Q = crossoverUnitBrownianOpenGridProductLaw K[k] t :=
    tendsto_nhds_unique hQ (tendsto_crossoverChannelIidOpenGridLaw K[k] t l hl)
  exact ⟨σ, by simpa only [hB] using h⟩

end NHBandPoisson
