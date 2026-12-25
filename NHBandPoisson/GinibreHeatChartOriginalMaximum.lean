module

public import NHBandPoisson.GinibreHeatChartOriginalPrefixes
public import NHBandPoisson.GinibreSpectralBridgeGaugedMaximum

/-! Uniform maximal displacement for the actual Schur angular path. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

set_option maxHeartbeats 7500000 in
theorem exists_ginibreHeatChart_original_maximum_le (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R s : ℝ, 0<R ∧ 0<s ∧ ∀ b D : ℝ, 0≤b → b<1 → 0<D →
      ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, 2≤j → ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ →
      ∀ l : ℕ, 1≤l → (l+1:ℝ)*τ≤T → ∀ q ∈ Icc (0:ℝ) qMax,
      ∀ ε : ℝ, ∀ ζ : G[k] → M[k], Measurable ζ →
      (∀ v, (ζ v).IsHermitian ∧ ‖ζ v‖≤s) →
      (∀ v, ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      (∀ v, ε≤ginibreAngularStepEnergy v → ζ v=0) →
      let Ω := Fin (l+1) → G[k]
      let S : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
      let ν := ginibreSpectralHeatBridge k τ l
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ∀ ξ : Ω → Fin (l+1) → M[k], Measurable ξ →
      ∀ hHerm : ∀ x i, (ξ x i).IsHermitian,
      (∀ x i, ‖ξ x i‖≤R) →
      (∀ x, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=ζ ∘ x) →
      (∀ x i, ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) →
      let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
      Measurable γ ∧
      (∀ᵐ x ∂ν.restrict S, ginibreOrderedFinProduct (γ x)=1) ∧
      eLpNorm (fun x ↦ ginibreHeatPrefixMaximum (γ x)) ((2*j:ℕ):ℝ≥0∞) (ν.restrict S)≤
        ENNReal.ofReal (C*Real.sqrt ((l+1:ℝ)*τ)) := by
  obtain ⟨R,s,hR,hs,hGauge⟩ := exists_ginibreHeatChart_original_prefixes_and_gauge k hk hq₀ hq₁
  refine ⟨R,s,hR,hs,fun b D hb hb₁ hD ↦ ?_⟩
  obtain ⟨T₁,C₁,K,hT₁,hC₁,hK,H⟩ := hGauge b D hb hb₁ hD
  obtain ⟨T₂,hT₂,hMax⟩ := exists_eLpNorm_ginibreSpectralHeatBridge_gauged_maximum_le k hk hK.le
  refine ⟨min T₁ T₂,lt_min hT₁ hT₂,fun j hj ↦ ?_⟩
  obtain ⟨C,hC,hBound⟩ := hMax j hj
  refine ⟨C,hC,?_⟩
  intro τ hτ l hl hTime q hq ε ζ hζ hz hExp hZero Ω S ν p β₀ β₁ ξ hξ hHerm hξR hTransfer hMem γ
  obtain ⟨hγ,hClosed,_,a,he,ha⟩ := H τ hτ l hl (hTime.trans (min_le_left _ _)) q hq ε ζ hζ
    hz hExp hZero ξ hξ hHerm hξR hTransfer hMem
  have hS : MeasurableSet S := by
    have he' : S=⋂ i : Fin (l+1), {x : Ω | ginibreAngularStepEnergy (x i)<ε} := by
      ext x
      simp [S]
    rw [he']
    exact MeasurableSet.iInter (fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const)
  exact ⟨hγ,hClosed,hBound τ hτ l hl (hTime.trans (min_le_right _ _)) S hS γ a hγ he
    (fun x _ i ↦ ha x i)⟩

end NHBandPoisson
