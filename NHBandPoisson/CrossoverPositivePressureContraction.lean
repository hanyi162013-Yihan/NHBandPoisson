module

public import NHBandPoisson.CrossoverPositiveTruePressure
public import NHBandPoisson.CrossoverStationaryQuarticContraction

/-! The unclipped positive pressure is the difference of a quartic
Gaussian contraction and half of the cubic Wick variance, with the
signs specified by the real likelihood. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => GinibreHermitianComponent (k+1) → RingIncrements (n+1)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)

def crossoverPositivePressure (k : ℕ) (q : ℝ) : ℝ :=
  -crossoverStationaryQuarticMean k q+crossoverPositiveWickVariance k q/2

theorem crossoverPositivePressure_critical_eq_contractions (k : ℕ) :
    let s := Real.sqrt 3
    let v := 3*s/2
    let r := s-2
    crossoverPositivePressure k 0=
      -crossoverGaussianQuarticContraction (crossoverAdjacentFrameCovariance
        (GinibreHermitianComponent (k+1)) v (r*v)) (crossoverAdjacentGaussianQuartic k 0)+
      v^3*crossoverAdjacentWickARContraction crossoverFrameWickComponentLag crossoverFrameWickComponentLabel
        (crossoverCubicWickComponentCoefficient (k:=k) 0) (crossoverAdjacentCubicLagFactors r)/2 := by
  intro s v r
  unfold crossoverPositivePressure
  rw [crossoverStationaryQuarticMean_critical_eq_contraction,crossoverPositiveWickVariance_critical]

theorem exists_tendsto_crossoverPositiveTrueLikelihoodTests_contraction
    (k : ℕ) (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀≤1-δ)
    (hδ : 0<δ) (hδ' : δ≤1) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℕ) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Z n (u : U[k,l n]) := -(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ Q : ProbabilityMeasure X[k+1],Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u,(Real.exp (Z n u):ℂ)*f (Y n u) ∂(μ n : Measure U[k,l n]))
          atTop (𝓝 ((Real.exp (τ*crossoverPositivePressure k q₀):ℂ)*∫ x,f x ∂(Q : Measure X[k+1]))) := by
  intro μ Z Y
  obtain ⟨σ,Q,hVariance,hReference,h⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests_and_reference_with_variance
    k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  refine ⟨Q,hReference,?_⟩
  simpa only [hVariance,crossoverPositivePressure] using h

end NHBandPoisson
