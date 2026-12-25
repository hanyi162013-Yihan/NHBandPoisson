module

public import PeriodicBands.ComparableSingularBounds
public import PeriodicBands.OriginalVariableOutside

/-! # C.10 on concrete original comparable-width block laws

All singular estimates, the total-variance norm cap, and the second moment
of the off-diagonal H0 scale are proved on the original sampling law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem finite_family_original_comparable_C10
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ r : ℕ,
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, ∀ hDim : variableBlockDimension v r = M, (∀ k < r, M ≤ R * v k) →
      ∀ tags : (k : ℕ) → Fin (v k) → Fin (v k) → F,
      ∀ θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ,
      (∀ k < r, ∀ i j, θ k i j ∈ Set.Icc ell L) →
      ∀ outsideLaws : Fin M → Fin M → RealEntryLaw, ∀ η : Fin M → Fin M → ℝ,
      ∀ B C : ℝ, (∑ i, ∑ j, η i j ^ 2 / M) ≤ B * M → 0 ≤ C →
      ∀ D : Matrix (Fin M) (Fin M) ℂ, ‖D‖ ≤ C →
      (originalVariableBlockLaw
        (Measure.pi (fun i => Measure.pi (fun j => (outsideLaws i j).law))) laws v tags r).real
        {z | matrixSingularValues
            (variableOriginalMatrix v θ r (originalVariableOutside v r M hDim η D) z) (M - 1) <
            1 / (M : ℝ) ^ variableInverseExponent r ∨
          ∃ j : Fin M, (M : ℝ) ^ (1 / 4 : ℝ) ≤ j.val ∧
            matrixSingularValues
              (variableOriginalMatrix v θ r (originalVariableOutside v r M hDim η D) z) (M - j.val - 1) <
              (1 / (coarsePowerQuantileConstant c r *
                variableOutsideScale v r M (originalVariableOutside v r M hDim η D)
                  (variableOutside v r z) ^ (5 ^ r))) * ((j.val : ℝ) / M) ^ (5 ^ r)} ≤
        min 1 (2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  obtain ⟨c, hc, hBounds⟩ := finite_family_original_comparable_singular_bounds laws hell hL
  refine ⟨c, hc, ?_⟩
  intro R hR r
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds R hR r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with M hTail hM
  intro v hDim hAspect tags θ hθ outsideLaws η B C hVariance hC D hD
  let μ := Measure.pi (fun i => Measure.pi (fun j => (outsideLaws i j).law))
  let off := originalVariableOutside v r M hDim η D
  have hRaw := hTail v hDim hAspect tags θ hθ (Fin M → Fin M → ℝ) μ inferInstance
    off (originalVariableOutside_measurable v r M hDim η D)
  have hCap := variable_outside_norm_cap_probability μ (show 0 < M by omega) off
    (original_variable_outside_energy_integrable v r M hDim outsideLaws η D)
    (original_variable_outside_energy_expectation v r M hDim outsideLaws η D hVariance hC hD)
  have hCapTerm : (r : ℝ) * μ.real {ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω)} ≤
      2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 := by
    apply (mul_le_mul_of_nonneg_left hCap (Nat.cast_nonneg r : (0 : ℝ) ≤ r)).trans_eq
    ring
  apply hRaw.trans
  apply min_le_min le_rfl
  exact add_le_add (add_le_add hCapTerm le_rfl) le_rfl

end PeriodicBands
