module

public import NHBandPoisson.CrossoverCompactBridgeStepDomination
public import NHBandPoisson.CrossoverCompactHeatCubicCutoffInvariant

/-! A fixed chart cutoff is asymptotically immaterial on the entire
positive-time compact lattice bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

set_option maxHeartbeats 12000000 in
theorem tendsto_measure_crossoverCompactBridgeLog_diff_zero (k : ℕ) (hk : 0<k)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (L : ℕ→ℕ)
    {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hTime : ∀ᶠ n in atTop,a≤(L n+2:ℝ)*t n ∧ (L n+2:ℝ)*t n≤b)
    (ζ₁ ζ₂ : G[k]→M[k]) {ε₁ ε₂ : ℝ} (hε₁ : 0<ε₁) (hε₂ : 0<ε₂)
    (hζ₁ : ∀ u,ginibreAngularStepEnergy u<ε₁ → ζ₁ u=ginibreHermitianLogNear u.val)
    (hζ₂ : ∀ u,ginibreAngularStepEnergy u<ε₂ → ζ₂ u=ginibreHermitianLogNear u.val) :
    let ν n := ginibreSpectralHeatBridge k (t n) (1+L n)
    Tendsto (fun n ↦ ν n {x | (ζ₁ ∘ x)≠(ζ₂ ∘ x)}) atTop (𝓝 0) := by
  intro ν
  obtain ⟨D,hD,hStep⟩ := exists_crossoverCompactBridge_step_le k ha hab
  have hUpper : ∀ᶠ n in atTop,((1+L n+1:ℕ):ℝ)*t n≤b := by
    filter_upwards [hTime] with n hn
    convert hn.2 using 1
    push_cast
    ring
  refine tendsto_measure_crossoverCompactHeatLog_diff_zero_of_step_domination
    k hk t ht ht₀ (fun n ↦ 1+L n+1) b hUpper ν D hD.le ?_ ζ₁ ζ₂ hε₁ hε₂ hζ₁ hζ₂
  filter_upwards [hTime] with n hn
  exact hStep (ht n) (L n) hn.1 hn.2

end NHBandPoisson
