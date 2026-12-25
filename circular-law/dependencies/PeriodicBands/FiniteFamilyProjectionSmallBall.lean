module

public import PeriodicBands.ProjectionFromSelectedComponents

/-! # Original finite-family complex projection concentration for contractions

All constants are extracted from the fixed original centered unit-variance
law family. No boundedness assumption is placed on the original entries.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem finite_family_complex_projection_contraction {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ m n : ℕ, ∀ tags : Fin n → F,
      ∀ T : Matrix (Fin m) (Fin n) ℂ, ‖T‖ ≤ 1 → ∀ b : Fin m → ℂ,
      (Measure.pi (fun j => (laws (tags j)).law)).real
        {x : Fin n → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
          a * ∑ i, ∑ j, ‖T i j‖ ^ 2} ≤
        3 * Real.exp (-c * ∑ i, ∑ j, ‖T i j‖ ^ 2) := by
  obtain ⟨p, δ, hp, hδ, boxes, ρ, hFamily⟩ := finite_family_common_selectors laws
  obtain ⟨B, v, hB, hv, hUniform⟩ := finite_family_selected_uniform_bounds laws boxes
  letI : ∀ f, IsProbabilityMeasure (ρ f) := fun f => (hFamily f).1
  let a := v * (p : ℝ) / 8
  let c1 := realProjectionFailureRate (2 * B) v * (p : ℝ) / 2
  let c2 := (p : ℝ) ^ 2 / 2
  let c := min c1 c2
  have hc1 : 0 < c1 := by
    have hRate := realProjectionFailureRate_pos (2 * B) hv
    dsimp only [c1]
    positivity
  have hc2 : 0 < c2 := by dsimp only [c2]; positivity
  refine ⟨a, c, by dsimp only [a]; positivity, lt_min hc1 hc2, ?_⟩
  intro m n tags T hT b
  have hSample (j : Fin n) := original_direct_selected_sampling (laws (tags j)) (boxes (tags j)) p (ρ (tags j))
    (hFamily (tags j)).2.1
  have hRaw := projection_concentration_from_selected_components
    (fun j => (laws (tags j)).law) (fun j => (boxes (tags j)).selectedLaw) (fun j => ρ (tags j)) p hp hSample
    hB.le hv (fun j => (hUniform (tags j)).1) (fun j => (hUniform (tags j)).2) T hT b
  apply hRaw.trans
  let S := ∑ i, ∑ j, ‖T i j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hFirst : Real.exp (-c1 * S) ≤ Real.exp (-c * S) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left c1 c2) hS
    linarith
  have hSecond : Real.exp (-c2 * S) ≤ Real.exp (-c * S) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right c1 c2) hS
    linarith
  change 2 * Real.exp (-c1 * S) + Real.exp (-c2 * S) ≤ 3 * Real.exp (-c * S)
  linarith

end PeriodicBands
