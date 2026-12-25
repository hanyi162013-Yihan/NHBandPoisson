module

public import NHBandPoisson.CrossoverAdjacentWickARVariance
public import NHBandPoisson.CrossoverPositiveFrameWickReadout
public import NHBandPoisson.CrossoverFrameWickGaussianLimit
public import NHBandPoisson.CrossoverCompactCriticalFilterVariance

/-! The Gaussian variance of the actual positive-frame Wick score
is the finite crossing contraction of its adjacent Taylor coefficients. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "μ[" k "," L "]" => Measure.pi (fun _ : Fin L×K[k] ↦ gaussianReal 0 1)

def crossoverPositiveWickVariance (k : ℕ) (q : ℝ) : ℝ :=
  (crossoverScalarInfiniteVariance q)^3*
    crossoverAdjacentWickARContraction crossoverFrameWickComponentLag crossoverFrameWickComponentLabel
      (crossoverCubicWickComponentCoefficient (k:=k) q)
      (crossoverAdjacentCubicLagFactors (crossoverScalarARParameter q))

theorem crossoverPositiveWickVariance_critical (k : ℕ) :
    crossoverPositiveWickVariance k 0=(3*Real.sqrt 3/2)^3*
      crossoverAdjacentWickARContraction crossoverFrameWickComponentLag crossoverFrameWickComponentLabel
        (crossoverCubicWickComponentCoefficient (k:=k) 0)
        (crossoverAdjacentCubicLagFactors (Real.sqrt 3-2)) := by
  rw [crossoverPositiveWickVariance,crossoverScalarInfiniteVariance_critical,crossoverScalarARParameter_critical]

theorem tendsto_integral_sq_crossoverNormalizedFrameWickSum (k : ℕ) {δ q₀ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ ∫ x,(crossoverNormalizedFrameWickSum (k:=k) (L:=L n)
      (q n) (crossoverScalarARWeight (q n) (L n)) (L n) x)^2 ∂μ[k,L n])
      atTop (𝓝 (crossoverPositiveWickVariance k q₀)) := by
  simp only [crossoverNormalizedFrameWickSum_eq_adjacentWickScore,crossoverPositiveWickVariance]
  exact tendsto_integral_sq_crossoverAdjacentWickScore_AR
    crossoverFrameWickComponentLag crossoverFrameWickComponentLabel hδ hδ' h₀ h₀' q hq hBulk L hL
    (fun n ↦ crossoverCubicWickComponentCoefficient (q n))
    (crossoverCubicWickComponentCoefficient q₀)
    (fun b ↦ (continuous_crossoverCubicWickComponentCoefficient b).continuousAt.tendsto.comp hq)

theorem tendstoInDistribution_crossoverNormalizedFrameWickSum (k : ℕ) {δ q₀ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    TendstoInDistribution (fun n ↦ crossoverNormalizedFrameWickSum (k:=k) (L:=L n)
      (q n) (crossoverScalarARWeight (q n) (L n)) (L n))
      atTop (id : ℝ→ℝ) (fun n ↦ μ[k,L n]) (gaussianReal 0 (crossoverPositiveWickVariance k q₀).toNNReal) := by
  obtain ⟨σ,hG,hM⟩ := exists_gaussianLimit_and_secondMoment_crossoverNormalizedFrameWickSum k
    hδ hδ' h₀ h₀' q hq hBulk L hL
  have hCon := tendsto_integral_sq_crossoverNormalizedFrameWickSum k hδ hδ' h₀ h₀' q hq hBulk L hL
  have hσ : (σ:ℝ)=crossoverPositiveWickVariance k q₀ := tendsto_nhds_unique hM hCon
  rw [← hσ,Real.toNNReal_coe]
  exact hG

end NHBandPoisson
