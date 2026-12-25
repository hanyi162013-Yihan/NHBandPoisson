module

public import PeriodicBands.ComplexParametricLeastSingularSupport
public import PeriodicBands.LinearLeastSingularRate

/-! # The genuinely complex weak floor has square-root failure at a linear support size -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem finite_family_complex_least_singular_linear_support
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a c K : ℝ, 0 < a ∧ 0 < c ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ U : ℝ, 0 ≤ U → ∀ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ‖D‖ ≤ U →
      let γ := a / (2 * Real.sqrt (n + 1 : ℕ))
      let β := sparseNormalScale (n + 1) γ (U + (n + 1 : ℕ) ^ (2 : ℕ))
      (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | matrixSingularValues (complexRectangularNoise θ x + D) n <
          min (γ / 2) (β * (c * β / Real.sqrt (n + 1 : ℕ)))} ≤ K / Real.sqrt (n + 1 : ℕ) := by
  obtain ⟨a, ha, hProjection, hConj⟩ := finite_family_complex_original_and_conjugate_row_bounds laws hell hL
  obtain ⟨c, C, hc, hC, hScalar⟩ := finite_family_complex_weighted_scalar_concentration (fun f => conjugateComplexEntryLaw (laws f)) hell
  obtain ⟨M, hM, hBudget⟩ := linear_support_distance_failure_exponential ha
  let K := linearLeastSingularRateConstant a (L ^ 2) C M
  refine ⟨a, c, K, ha, hc, linear_least_singular_rate_constant_pos ha (sq_nonneg L) hC.le M, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hBudget
  filter_upwards [eventually_ge_atTop (max N (2 * M))] with n hn
  intro tags θ hθ U hU D hD
  let w := n + 1
  let k := w / M - 1
  have hMPos : 0 < M := by omega
  have hwM : M ≤ w := by dsimp only [w]; omega
  have hBounds := linear_support_dimension_bounds hMPos hwM
  have hkEq : k + 1 = w / M := by dsimp only [k]; omega
  have hHalf : 2 * (w / M) ≤ w :=
    (Nat.mul_le_mul_right (w / M) (show 2 ≤ M by omega)).trans hBounds.2.2.1
  have hkn : k < n := by dsimp only [w, k] at *; omega
  have hGapNat : w ≤ 2 * (n - k) := by dsimp only [w] at *; omega
  have hGapReal : (w : ℝ) ≤ 2 * (n - k : ℕ) := by exact_mod_cast hGapNat
  have hGap : (w : ℝ) / 2 ≤ (n - k : ℕ) := by linarith
  have hBud := hN w (by dsimp only [w]; omega)
  have hFull := hBud w k (by omega) hkEq
  have hOmitted := hBud n k (by dsimp only [w]; omega) hkEq
  have hθB : ∀ i j, ‖θ i j‖ ^ 2 ≤ L ^ 2 := by
    intro i j
    exact (sq_le_sq₀ (norm_nonneg (θ i j)) hL.le).mpr (hθ i j).2
  have hRaw := complex_least_singular_parametric_support hProjection hConj ha hScalar hC.le (sq_nonneg L) hU
    hkn hGap hFull hOmitted tags θ hθ hθB D hD
  rw [hkEq] at hRaw
  exact hRaw.trans (linear_least_singular_averaged_failure_rate ha (sq_nonneg L) hC.le hMPos hwM)

end PeriodicBands
