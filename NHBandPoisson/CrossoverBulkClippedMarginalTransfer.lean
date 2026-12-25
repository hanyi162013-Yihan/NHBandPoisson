module

public import NHBandPoisson.CrossoverBulkPhysicalRetainedSteps
public import NHBandPoisson.CrossoverMovingMarkProduct

/-! Small positive and angular source errors transfer from their
marginals to the retained Schur product. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Y[" l "]" => J[l]→G
local notation "E[" l "]" => (J[l]→M)×(Y[l]×(Fin l→X))

theorem tendsto_measure_crossoverBulkRetainedPositiveMarginal_sub
    (l : ℕ→ℕ) (u : G) (Z : ∀ n,Y[l n]→V[l n]) (b : ℕ→ℝ) (hb : Tendsto b atTop (𝓝 0))
    (μ : ∀ n,Measure (J[l n]→M)) (ν : ∀ n,Measure (Y[l n]))
    (κ : ∀ n,Measure (Fin (l n)→X)) [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    {C : ℝ≥0∞} (hC : C≠⊤) (hMass : ∀ᶠ n in atTop,(μ n) univ*(ν n) univ≤C)
    (P P₀ : ∀ n,(Fin (l n)→X)→ℝ) :
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let Cut n := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    (∀ e>0,Tendsto (fun n ↦ κ n {v |
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n v) i)≤b n) ∧
      e < |P n v-P₀ n v|}) atTop (𝓝 0)) →
    ∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e < |P n v.2.2-P₀ n v.2.2|}) atTop (𝓝 0) := by
  intro x ρ Cut hP e he
  let S n : Set (Fin (l n)→X) := {v |
    (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n v) i)≤b n) ∧
    e < |P n v-P₀ n v|}
  have hT := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp (hP e he)
  rw [mul_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hMass,hb.eventually_le_const zero_lt_one] with n hm hn
  have hIn : {v : E[l n] | v∈Cut n ∧ e < |P n v.2.2-P₀ n v.2.2|}⊆univ×ˢ(univ×ˢS n) := by
    rintro v ⟨hv,hFar⟩
    have ht := crossoverBulkRetainedNormalizedChart_physical_steps (fun _ : Y[l n] ↦ u) (Z n) hn hv
    exact ⟨mem_univ _,mem_univ _,fun i ↦ (ht.2 i).1,hFar⟩
  refine (measure_mono hIn).trans ?_
  change ((μ n).prod ((ν n).prod (κ n))) (univ×ˢ(univ×ˢS n))≤C*κ n (S n)
  rw [Measure.prod_prod,Measure.prod_prod,← mul_assoc]
  exact mul_le_mul' hm le_rfl

theorem tendsto_measure_crossoverBulkRetainedAngularMarginal_sub
    (l : ℕ→ℕ) (u : G) (Z : ∀ n,Y[l n]→V[l n]) (b : ℕ→ℝ)
    (μ : ∀ n,Measure (J[l n]→M)) (ν : ∀ n,Measure (Y[l n]))
    (κ : ∀ n,Measure (Fin (l n)→X)) [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    {C : ℝ≥0∞} (hC : C≠⊤) (hMass : ∀ᶠ n in atTop,(μ n) univ*(κ n) univ≤C)
    (S : ∀ n,Set (Y[l n])) (hS : ∀ n,MeasurableSet (S n))
    (U U₀ : ∀ n,Y[l n]→ℂ) (hU : ∀ n,Measurable (U n)) (hU₀ : ∀ n,Measurable (U₀ n)) :
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let Cut n := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    (∀ᶠ n in atTop,∀ᵐ v ∂ρ n,v∈Cut n → v.2.1∈S n) →
    Tendsto (fun n ↦ ∫⁻ y in S n,‖U n y-U₀ n y‖ₑ ∂ν n) atTop (𝓝 0) →
    ∀ e>0,Tendsto (fun n ↦ ρ n {v | v∈Cut n ∧ e<‖U n v.2.1-U₀ n v.2.1‖}) atTop (𝓝 0) := by
  intro ρ Cut hCut hL e he
  have hT := tendsto_measure_crossoverMovingMark_error_of_lintegral ν S hS U U₀ hU hU₀ hL e he
  let B n : Set (Y[l n]) := {y | y∈S n ∧ e<‖U n y-U₀ n y‖}
  have hUpper := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hT
  rw [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hMass,hCut] with n hm hn
  have hIn : {v : E[l n] | v∈Cut n ∧ e<‖U n v.2.1-U₀ n v.2.1‖} ≤ᵐ[ρ n]
      (univ×ˢ(B n×ˢuniv)) := hn.mono fun v h ⟨hv,hFar⟩ ↦ ⟨mem_univ _,⟨h hv,hFar⟩,mem_univ _⟩
  refine (measure_mono_ae hIn).trans ?_
  change ((μ n).prod ((ν n).prod (κ n))) (univ×ˢ(B n×ˢuniv))≤C*ν n (B n)
  rw [Measure.prod_prod,Measure.prod_prod]
  calc
    _ = ((μ n) univ*(κ n) univ)*ν n (B n) := by ac_rfl
    _ ≤ _ := mul_le_mul' hm le_rfl

end NHBandPoisson
