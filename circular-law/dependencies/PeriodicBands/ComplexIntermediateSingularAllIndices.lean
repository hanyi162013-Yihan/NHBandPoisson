module

public import PeriodicBands.ComplexFiniteFamilyIntermediateSingular

/-! # The fresh-square quantile estimate at every nontrivial index

Monotonicity extends (C.28) beyond half the square width. The constants
remain uniform in the deterministic deformation and in the original labels.
-/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_complex_intermediate_singular_all_indices
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ w j : ℕ, 4 ≤ w → 2 ≤ j → j < w →
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℂ,
      (∀ i k, ‖θ i k‖ ∈ Set.Icc ell L) → ∀ D : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i : Fin w => Measure.pi (fun k => (laws (tags i k)).law))).real
        {x | matrixSingularValues (complexRectangularNoise θ x + D) (w - j - 1) < c * j / w} ≤
        min 1 (3 * w * Real.exp (-c * j)) := by
  obtain ⟨c, hc, hTail⟩ := finite_family_complex_intermediate_singular laws hell hL
  refine ⟨c / 2, by positivity, ?_⟩
  intro w j hw hj hjw tags θ hθ D
  let k := min j (w / 2)
  have hk : 2 ≤ k := by dsimp only [k]; omega
  have hkHalf : 2 * k ≤ w := by dsimp only [k]; omega
  have hkj : k ≤ j := Nat.min_le_left _ _
  have hjk : j ≤ 2 * k := by dsimp only [k]; omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hkjR : (j : ℝ) ≤ 2 * k := by exact_mod_cast hjk
  have hScale : c / 2 * j / w ≤ c * k / w :=
    div_le_div_of_nonneg_right (by nlinarith) hwR.le
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun k => (laws (tags i k)).law))
  have hSub : {x : Fin w → Fin w → ℂ |
      matrixSingularValues (complexRectangularNoise θ x + D) (w - j - 1) < c / 2 * j / w} ⊆
      {x | matrixSingularValues (complexRectangularNoise θ x + D) (w - k - 1) < c * k / w} := by
    intro x hx
    have hMono := (complexRectangularNoise θ x + D).toEuclideanLin.singularValues_antitone
      (show w - j - 1 ≤ w - k - 1 by omega)
    exact lt_of_le_of_lt hMono (lt_of_lt_of_le hx hScale)
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  apply (hTail w k hk hkHalf tags θ hθ D).trans
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
  positivity

end PeriodicBands
