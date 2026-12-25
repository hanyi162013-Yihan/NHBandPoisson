module

public import NHBandPoisson.CrossoverDriverWickActionFreeGrid

/-! The physical free-driver grid and the positive Wick action have
the same product limit on the original recursive sampling space. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "G[" k "," r "]" => Fin (r+1) → K[k] → ℝ

def crossoverHierarchicalFrameDriverProbability (n : ℕ) (q W : ℝ) (k : ℕ) :
    ProbabilityMeasure (CrossoverHierarchicalFrameDrivers n k) :=
  ⟨crossoverHierarchicalFrameDriverLaw n q W k,
    isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw n q W k⟩

theorem exists_tendsto_crossoverDriverWickActionWithFreeOpenGrid (k : ℕ)
    {r : ℕ} (t : Fin (r+1) → unitInterval) (ht : StrictMono t) (h₀t : t 0=0) (h₁t : t (Fin.last r)=1)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n)
    (hRatio : Tendsto (fun n ↦ ((l n+1 : ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let μ n := crossoverHierarchicalFrameDriverProbability (l n) (q n) (W n) (k+1)
    let K n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let Q := crossoverUnitBrownianOpenGridProductLaw K[k] t
    ∃ σ : ℝ≥0, Tendsto (fun n ↦ (μ n).map (crossoverDriverWickActionWithFreeOpenGrid (K n) (q n) (W n) t))
      atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod
        (Q.map (fun x : G[k,r] ↦ (Real.sqrt τ * crossoverOpenGaussianScale q₀) • x)))) := by
  intro μ K Q
  obtain ⟨σ,h⟩ := exists_tendsto_crossoverFrameWickActionWithOpenGrid k t ht h₀t h₁t hδ hδ' h₀ h₀'
    q hq hBulk l hl W hRatio
  refine ⟨σ, h.congr' ?_⟩
  filter_upwards [hBulk, hl.eventually_ge_atTop 1] with n hB hn
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  exact (map_crossoverDriverWickActionWithFreeOpenGrid hB.1 hδ hδ' hB.2 (hW n) hn t).symm

end NHBandPoisson
