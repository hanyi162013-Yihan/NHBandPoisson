module

public import NHBandPoisson.MeanSpectralDensity
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The density limit and the uniform Laplace-functional assertion of Theorem 1.4. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

/-- Infinite-length mean density defined by the finite-box limit on each bulk disk. -/
def IsBulkMeanDensity (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ W : ℕ, 1 ≤ W → ∀ δ : ℝ, 0 < δ → δ < 1 →
    TendstoUniformlyOn (fun ℓ z ↦ (finiteRingDensity W ℓ z).toReal) (ν W) atTop (bulk δ)

/-- Laplace functional of the scaled eigenvalue counting process in a periodic box. -/
noncomputable def ringSpectralLaplace (ν : ℕ → ℂ → ℝ) (W ℓ : ℕ) (z : ℂ) (f : ℂ → ℝ) : ℝ :=
  ∫ A, Real.exp (-(∑ j, f ((Real.sqrt (((W * ℓ : ℕ) : ℝ) * ν W z) : ℂ) *
      (orderedEigenvalues A j - z)))) ∂matrixLaw W ℓ

/-- Laplace functional of unit-intensity planar Poisson counts. -/
noncomputable def unitPlanarPoissonLaplace (f : ℂ → ℝ) : ℝ :=
  Real.exp (-(∫ w : ℂ, (1 - Real.exp (-f w))))

/-- Theorem 1.4, stated using its uniform Laplace-functional conclusion. -/
def Theorem1_4 : Prop :=
  ∃ ν : ℕ → ℂ → ℝ, IsBulkMeanDensity ν ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∃ c : ℝ, 0 < c ∧ ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ ν W z) ∧
      ∀ (W L : ℕ → ℕ),
        (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
        Tendsto (fun n ↦ W n * L n) atTop atTop →
        Tendsto (fun n ↦ (W n : ℝ) * Real.log (((W n * L n : ℕ) : ℝ)) ^ (3 / 2 : ℝ) /
          Real.sqrt ((W n * L n : ℕ) : ℝ)) atTop (𝓝 0) →
        ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0 ≤ f w) →
          TendstoUniformlyOn (fun n z ↦ ringSpectralLaplace ν (W n) (L n) z f)
            (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ)

end NHBandPoisson
