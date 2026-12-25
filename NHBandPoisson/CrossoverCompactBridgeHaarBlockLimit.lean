module

public import NHBandPoisson.CrossoverCompactBridgeGaussianBlockLimit
public import NHBandPoisson.CrossoverCompactHaarFilteredScore

/-! The local Haar log-density quadratic has an explicit limit
on the bridge after a fixed-length linear filter. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem exists_tendsto_measureReal_crossoverCompactBridge_haarBlockScore
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (N : ℕ) (w : Fin (N+1)→ℝ),
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let y n := crossoverCompactStandardizedLog ζ (t n)
      let Y n (x : Fin (l n+1)→G[k]) := if h : N+1≤l n+1 then
        t n*(∑ i,crossoverCyclicBlockScore h (fun z ↦ crossoverCompactHaarWeightedScore k w (y n ∘ z)) x i)
        else 0
      ∀ b>0,Tendsto (fun n ↦ (ν n).real {x | b < |Y n x-T*((∑ j,(w j)^2)*(-2*crossoverCompactHeatTimeCoefficient k))|})
        atTop (𝓝 0) := by
  have hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(t n)^2) atTop (𝓝 0) := by
    simpa only [pow_two,mul_assoc,mul_zero] using hTime.mul ht₀
  obtain ⟨ε,ζ,hε,hεδ,hMeas,hOdd,hHerm,hLog,hZero,hNorm,hMom,hLimit⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_gaussianBlockScore
      k hk hδ hs hT l t t ht ht₀ hTime hl hTime hSmall
  refine ⟨ε,ζ,hε,hεδ,hMeas,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro N w ν y Y b hb
  obtain ⟨C,hC,hGrowth⟩ := exists_norm_crossoverCompactHaarWeightedScore_le k
  have hD : 0≤C*∑ j,(w j)^2 := mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h := hLimit N 2 (by decide) _ hD _ (continuous_crossoverCompactHaarWeightedScore k w)
    (hGrowth w) b hb
  rw [integral_crossoverCompactHaarWeightedScore_gaussian k hk w] at h
  exact h

end NHBandPoisson
