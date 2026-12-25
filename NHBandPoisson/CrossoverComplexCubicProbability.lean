module

public import NHBandPoisson.CrossoverFiniteProbabilityAssembly
public import NHBandPoisson.CrossoverCubicRealRegressionExpansion

/-! The eight real contraction estimates imply the complex cubic
product estimate, keeping the cyclic sum inside the absolute value. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measure_crossoverComplexCubicProduct
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (X Y Z : ∀ n, Ω n → J n → ℂ)
    (hReal : ∀ (a b c : Fin 2) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ μ n {p | ε ≤
        |(∑ i, crossoverComplexRealPart a (X n p i) * crossoverComplexRealPart b (Y n p i) *
          crossoverComplexRealPart c (Z n p i)) / s n|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ n {p | ε ≤ ‖(∑ i, X n p i * Y n p i * Z n p i) / (s n : ℂ)‖}) atTop (𝓝 0) := by
  let F (n : ℕ) (p : Ω n) := ‖(∑ i, X n p i * Y n p i * Z n p i) / (s n : ℂ)‖
  let U := Fin 2 × Fin 2 × Fin 2
  let E (n : ℕ) (a : U) (p : Ω n) :=
    |(∑ i, crossoverComplexRealPart a.1 (X n p i) * crossoverComplexRealPart a.2.1 (Y n p i) *
      crossoverComplexRealPart a.2.2 (Z n p i)) / s n|
  refine tendsto_measure_crossoverFiniteErrors μ (Finset.univ : Finset U) F E
    (Eventually.of_forall fun n p ↦ ?_) (fun a _ ↦ hReal a.1 a.2.1 a.2.2) hε
  unfold F E
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hs n).le, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, abs_div, abs_of_pos (hs n), ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (norm_sum_mul_three_le_sum_abs_realParts (X n p) (Y n p) (Z n p)) (hs n).le

end NHBandPoisson
