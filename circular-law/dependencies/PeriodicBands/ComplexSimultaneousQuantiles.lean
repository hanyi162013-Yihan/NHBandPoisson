module

public import PeriodicBands.ComplexIntermediateSingularAllIndices

/-! # A simultaneous original-law quantile budget for one fresh square -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_complex_simultaneous_quantiles
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ w q₀ : ℕ, 4 ≤ w → 2 ≤ q₀ →
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℂ,
      (∀ i k, ‖θ i k‖ ∈ Set.Icc ell L) → ∀ D : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i : Fin w => Measure.pi (fun k => (laws (tags i k)).law))).real
        {x | ∃ j : Fin w, q₀ ≤ j.val ∧
          matrixSingularValues (complexRectangularNoise θ x + D) (w - j.val - 1) < c * j.val / w} ≤
        min 1 (3 * (w : ℝ) ^ 2 * Real.exp (-c * q₀)) := by
  obtain ⟨c, hc, hTail⟩ := finite_family_complex_intermediate_singular_all_indices laws hell hL
  refine ⟨c, hc, ?_⟩
  intro w q₀ hw hq₀ tags θ hθ D
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun k => (laws (tags i k)).law))
  let E := fun j : Fin w => {x : Fin w → Fin w → ℂ | q₀ ≤ j.val ∧
    matrixSingularValues (complexRectangularNoise θ x + D) (w - j.val - 1) < c * j.val / w}
  have hEach (j : Fin w) : ν.real (E j) ≤ 3 * w * Real.exp (-c * q₀) := by
    by_cases hj : q₀ ≤ j.val
    · have hEq : E j = {x : Fin w → Fin w → ℂ |
          matrixSingularValues (complexRectangularNoise θ x + D) (w - j.val - 1) < c * j.val / w} := by
        ext x
        simp only [E, Set.mem_ofPred_eq, hj, true_and]
      rw [hEq]
      apply (hTail w j.val hw (by omega) j.isLt tags θ hθ D).trans
      apply (min_le_right _ _).trans
      have hExp : Real.exp (-c * j.val) ≤ Real.exp (-c * q₀) := by
        apply Real.exp_le_exp.mpr
        have hjR : (q₀ : ℝ) ≤ j.val := by exact_mod_cast hj
        nlinarith
      exact mul_le_mul_of_nonneg_left hExp (by positivity)
    · have hEq : E j = ∅ := by
        ext x
        simp only [E, Set.mem_ofPred_eq, hj, false_and, Set.mem_empty_iff_false]
      rw [hEq, measureReal_empty]
      positivity
  apply le_min (measureReal_le_one (μ := ν))
  change ν.real {x | ∃ j, x ∈ E j} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hEach j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  nlinarith

end PeriodicBands
