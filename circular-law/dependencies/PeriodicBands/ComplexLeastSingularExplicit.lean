module

public import PeriodicBands.ComplexParametricLeastSingularSupport

/-! # Original-law least singular value with an explicit quantitative cutoff

All sparse, energy and scalar estimates are instantiated from the original
finite entry-law family. The exceptional probability is obtained by
averaging all large-coordinate witnesses, rather than choosing a random
column or a measurable singular vector.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable

theorem finite_family_complex_least_singular_explicit {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → CenteredUnitLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ U : ℝ, 0 ≤ U → ∀ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ‖D‖ ≤ U →
      let γ := a / (2 * Real.sqrt (n + 1 : ℕ))
      let β := sparseNormalScale (n + 1) γ (U + (n + 1 : ℕ) ^ (2 : ℕ))
      let p := 3 * Real.exp (-(a / 4) * (n + 1 : ℕ)) + L ^ 2 / (n + 1 : ℕ) ^ (3 : ℕ)
      (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | matrixSingularValues (complexRectangularNoise θ x + D) n <
          min (γ / 2) (β * (c * β / Real.sqrt (n + 1 : ℕ)))} ≤
        p + ((n + 1 : ℕ) : ℝ) / sparseMinorDimension (n + 1) *
          (p + C / Real.sqrt (sparseMinorDimension (n + 1) : ℝ)) := by
  obtain ⟨a, ha, hProjection, hConj⟩ := finite_family_complex_original_and_conjugate_row_bounds laws hell hL
  obtain ⟨c, C, hc, hC, hScalar⟩ := finite_family_complex_weighted_scalar_concentration (fun f => conjugateComplexEntryLaw (laws f)) hell
  refine ⟨a, c, C, ha, hc, hC, ?_⟩
  have hRatioSmall := sparseMinorDimension_ratio_tendsto_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((sparse_distance_failure_exponential ha).and hRatioSmall)
  filter_upwards [eventually_ge_atTop (max N 4)] with n hn
  intro tags θ hθ U hU D hD
  let w := n + 1
  have hw : 0 < w := by dsimp only [w]; omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hnw : n < w := by dsimp only [w]; omega
  have hBudget := (hN w (by dsimp only [w]; omega)).1
  have hRatio := (hN w (by dsimp only [w]; omega)).2
  let k := sparseMinorDimension w - 1
  have hSD := sparseMinorDimension_bounds hw
  have hkEq : k + 1 = sparseMinorDimension w := by dsimp only [k]; omega
  have hkw : k + 1 ≤ w := by omega
  have hDimSmall : 2 * sparseMinorDimension w ≤ w := by
    have hR := (div_lt_iff₀ hwR).mp hRatio
    have hReal : (2 : ℝ) * sparseMinorDimension w ≤ w := by linarith
    exact_mod_cast hReal
  have hkn : k < n := by dsimp only [w] at *; omega
  have hGap : (w : ℝ) / 2 ≤ (n - k : ℕ) := by
    have hNat : w ≤ 2 * (n - k) := by dsimp only [w] at *; omega
    have hReal : (w : ℝ) ≤ 2 * (n - k : ℕ) := by exact_mod_cast hNat
    linarith
  have hθB : ∀ i j, ‖θ i j‖ ^ 2 ≤ L ^ 2 := by
    intro i j
    exact (sq_le_sq₀ (norm_nonneg (θ i j)) hL.le).mpr (hθ i j).2
  have hFull := hBudget w k (by omega) hkEq
  have hOmitted := hBudget n k (by dsimp only [w]; omega) hkEq
  have hRaw := complex_least_singular_parametric_support hProjection hConj ha hScalar hC.le
    (sq_nonneg L) hU hkn hGap hFull hOmitted tags θ hθ hθB D hD
  rw [hkEq] at hRaw
  simpa only [w, Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] using hRaw

end PeriodicBands
