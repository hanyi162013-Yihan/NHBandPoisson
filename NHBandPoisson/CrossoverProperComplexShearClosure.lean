module

public import NHBandPoisson.CrossoverBrownianMeshEndpoint

/-! The two independent equal-variance real drivers of a proper
complex shear can be projected at the terminal time simultaneously. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "U" => C(unitInterval,ℂ)

def crossoverProperComplexShearReadout (p : P×P) : U :=
  (Real.sqrt 2)⁻¹ • crossoverComplexLogPath p.1 p.2

theorem continuous_crossoverProperComplexShearReadout :
    Continuous crossoverProperComplexShearReadout := by
  unfold crossoverProperComplexShearReadout
  exact continuous_smul.comp (continuous_const.prodMk continuous_crossoverComplexLogPath)

def crossoverProperComplexShearLaw (μ : ProbabilityMeasure P) : ProbabilityMeasure U :=
  (μ.prod μ).map crossoverProperComplexShearReadout

theorem continuous_crossoverProperComplexShearLaw :
    Continuous crossoverProperComplexShearLaw :=
  (ProbabilityMeasure.continuous_map continuous_crossoverProperComplexShearReadout).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

set_option maxHeartbeats 6700000 in
theorem tendsto_crossoverFrozenProperComplexShearClosure
    {J : Type*} [Fintype J] (q : ℕ→ℝ) {q₀ δ τ A B : ℝ}
    (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a b : (n : ℕ)→J→Fin (l n+2)) (w : ℕ→J→ℝ)
    (hab : ∀ n j,(a n j).val ≤ (b n j).val)
    (a₀ b₀ : J→unitInterval) (w₀ : J→ℝ)
    (ha : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ a n) atTop (𝓝 a₀))
    (hb : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ b n) atTop (𝓝 b₀))
    (hw : Tendsto w atTop (𝓝 w₀))
    (hWeights : ∀ j,0≤w₀ j) (hab₀ : ∀ j,a₀ j≤b₀ j) (hSome : ∃ j,0<w₀ j ∧ a₀ j<b₀ j)
    (hA : 0<A) :
    let b' (n : ℕ) (i : Fin (l n+1)) :=
      ∑ j,if (a n j).val ≤ i.val ∧ i.val < (b n j).val then w n j else 0
    (∀ᶠ n in atTop,(l n+1:ℝ)/W n≤B ∧ ∀ i,|b' n i|≤A) →
    let t := 3*τ/(2*(1-q₀))
    let P₀ (n : ℕ) := crossoverWeightedGaussianPrefixLaw (q n) (W n) (l n) (b' n)
    let Q := crossoverBrownianMeshLaw t a₀ b₀ w₀
    let R (ρ : ProbabilityMeasure P) :=
      ρ.map (crossoverTerminalRegressionPath
        (crossoverScalarTerminalCoefficient (crossoverPathEndpointCrossMoment ρ)))
    Tendsto (fun n ↦ crossoverProperComplexShearLaw (R (P₀ n))) atTop
      (𝓝 (crossoverProperComplexShearLaw (R Q))) := by
  intro b' hBound t P₀ Q R
  have hT : 0<t := by unfold t; have := sub_pos.mpr hq₀'; positivity
  have hWeak : Tendsto P₀ atTop (𝓝 Q) :=
    tendsto_crossoverWeightedGaussianPrefixLaw_of_mesh q hq₀ hq₀' hδ hδ' hq hBulk hQL
      l hL W hW hτ.le hRatio a b w hab a₀ b₀ w₀ ha hb hw
  have hQ := integrable_norm_sq_crossoverBrownianMeshLaw t a₀ b₀ w₀
  have hEnd := (crossoverBrownianMeshLaw_endpointCrossMoment_pos hT a₀ b₀ w₀
    hWeights hab₀ hSome).ne'
  have hClose : Tendsto (fun n ↦ R (P₀ n)) atTop (𝓝 (R Q)) :=
    tendsto_crossoverScalarWeightedGaussianClosureLaw hδ hδ' hA q W l b' hq hBulk hW
      hBound Q hWeak hQ hEnd
  exact continuous_crossoverProperComplexShearLaw.continuousAt.tendsto.comp hClose

end NHBandPoisson
