module

public import NHBandPoisson.PoissonColumnAllEndpoint
public import NHBandPoisson.PoissonColumnFixedEvaluation

/-! Equation (6.7) on every interval of the paper, including windows
touching one or both ends. The estimate uses the distance of the
nearest block of the window. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- Convert the distance of a window from both ends into a bound for
every site of the two endpoint blocks. -/
theorem poisson_window_end_distance (hn : 2 ≤ n) (k : Fin n) (l : ℕ)
    (hl : ∀ a ∈ revisedCoreBlocks k, l ≤ a.val ∧ a.val+l < n)
    (i : Site W 2) (a : Fin n) (ha : a ∈ revisedCoreBlocks k) :
    l ≤ openBlockDistance (revisedCoreEnds W hn i).1 a := by
  have hx : revisedCoreEnd (revisedCoreEnds W hn i).1 := revisedCoreEndBlock_end hn i.1
  obtain ⟨h₁,h₂⟩ := hl a ha
  unfold openBlockDistance
  unfold revisedCoreEnd at hx
  omega

/-- Equation (6.7), with l = 0 allowed. The norm is the
Hilbert–Schmidt norm in boundary orthonormal coordinates almost
surely by `ae_revisedCoreEvaluationNorm`. -/
theorem poisson_equation_6_7_all {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ d > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, ∀ hn : 2 ≤ n, n ≤ W^2 → ∀ w ∈ bulk δ,
    ∀ k : Fin n, ∀ l : ℕ, (∀ a ∈ revisedCoreBlocks k, l ≤ a.val ∧ a.val+l < n) →
    Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
    (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤
      C * Real.sqrt W * Real.exp (-(d/W)*(l:ℝ)) := by
  obtain ⟨C,hC,d,hd,h⟩ := poisson_equation_6_8_all hδ hδ'
  refine ⟨512*C,by positivity,d,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz k l hl
  rw [mul_assoc 512,mul_assoc 512]
  apply poisson_evaluation_of_end_columns hw hn k w (by positivity)
  intro i
  exact hW n hn hn' w hz _ (revisedCoreEndBlock_end hn i.1) k l
    (poisson_window_end_distance hn k l hl i)

/-- The two-term decay estimate at the same distance from the ends. -/
theorem poisson_equation_6_7_all_two_terms {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) (hε' : ε < 3/32) :
    ∃ C > 0, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, ∀ hn : 2 ≤ n, n ≤ W^2 → ∀ w ∈ bulk δ,
    ∀ k : Fin n, ∀ l : ℕ, (∀ a ∈ revisedCoreBlocks k, l ≤ a.val ∧ a.val+l < n) →
    Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
    (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤ C * Real.sqrt W *
      (Real.exp (-(3/32-ε)*((l:ℝ)/probeRatioScale W (‖w‖^2))) + Real.exp (-b*W)) := by
  obtain ⟨C,hC,b,hb,h⟩ := poisson_equation_6_8_all_two_terms hδ hδ' hε hε'
  refine ⟨512*C,by positivity,b,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz k l hl
  rw [mul_assoc 512,mul_assoc 512]
  apply poisson_evaluation_of_end_columns hw hn k w (by positivity)
  intro i
  exact hW n hn hn' w hz _ (revisedCoreEndBlock_end hn i.1) k l
    (poisson_window_end_distance hn k l hl i)

end NHBandPoisson
