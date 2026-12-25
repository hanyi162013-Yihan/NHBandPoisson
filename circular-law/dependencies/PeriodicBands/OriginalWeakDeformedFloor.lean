module

public import PeriodicBands.OriginalLeastSingularLinearSupport
public import PeriodicBands.WeakDeformedFloorScale

/-! # Revised equation (2.5) for the original real-entry array

Only the finite family of centered unit-variance real entry laws and the
fixed positive weight interval are assumed. The deterministic deformation
may be complex and has no norm restriction. The stronger arbitrary-power
failure estimate is a different theorem and is not asserted here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_original_weak_deformed_floor
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i j, θ i j ∈ Set.Icc ell L) →
      ∀ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | matrixSingularValues (originalRectangularNoise θ x + D) n <
          δ / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt (n + 1 : ℕ) *
            (1 + ‖D‖ + ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2)} ≤
        min 1 (K / Real.sqrt (n + 1 : ℕ)) := by
  obtain ⟨a, c, K, ha, hc, hK, hTail⟩ :=
    finite_family_original_least_singular_linear_support laws hell hL
  refine ⟨weakDeformedFloorConstant a c, K, weak_deformed_floor_constant_pos ha hc, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ D
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  have hCut := weak_deformed_floor_explicit_lower ha hc (norm_nonneg D) (by omega : 0 < n + 1)
  have hRaw := hTail tags θ hθ ‖D‖ (norm_nonneg D) D le_rfl
  apply le_min (measureReal_le_one (μ := ν))
  apply le_trans _ hRaw
  apply measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _)
  intro x hx
  exact lt_of_lt_of_le hx hCut

end PeriodicBands
