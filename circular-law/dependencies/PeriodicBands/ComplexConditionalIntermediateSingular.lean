module

public import PeriodicBands.ComplexIntermediateSingularAllIndices
public import PeriodicBands.MatrixSingularContinuity
public import PeriodicBands.ProductEventSections

/-! # Original-law quantiles with independent measurable deformation -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_complex_intermediate_singular_with_outside
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → CenteredUnitLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ w j : ℕ, 4 ≤ w → 2 ≤ j → j < w →
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℂ,
      (∀ i k, ‖θ i k‖ ∈ Set.Icc ell L) →
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin w) (Fin w) ℂ, Measurable D →
      (μ.prod (Measure.pi (fun i : Fin w => Measure.pi (fun k => (laws (tags i k)).law)))).real
        {z | matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) (w - j - 1) < c * j / w} ≤
        min 1 (3 * w * Real.exp (-c * j)) := by
  obtain ⟨c, hc, hTail⟩ := finite_family_complex_intermediate_singular_all_indices laws hell hL
  refine ⟨c, hc, ?_⟩
  intro w j hw hj hjw tags θ hθ μ hμ D hD
  letI : IsProbabilityMeasure μ := hμ
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun k => (laws (tags i k)).law))
  let E : Set (Ω × (Fin w → Fin w → ℂ)) :=
    {z | matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) (w - j - 1) < c * j / w}
  have hNoise : Continuous (complexRectangularNoise θ) := by unfold complexRectangularNoise; fun_prop
  have hMatrix : Measurable (fun z : Ω × (Fin w → Fin w → ℂ) =>
      complexRectangularNoise θ z.2 + D z.1) :=
    (hNoise.measurable.comp measurable_snd).add (hD.comp measurable_fst)
  have hE : MeasurableSet E := matrix_singular_lower_event_measurableSet _ hMatrix (w - j - 1) _
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ ω, ν.real {x | (ω, x) ∈ E} ≤ min 1 (3 * w * Real.exp (-c * j)) := by
    intro ω
    exact hTail w j hw hj hjw tags θ hθ (D ω)
  have h := integral_mono (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

theorem finite_family_complex_simultaneous_quantiles_with_outside
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → CenteredUnitLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ w q₀ : ℕ, 4 ≤ w → 2 ≤ q₀ →
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℂ,
      (∀ i k, ‖θ i k‖ ∈ Set.Icc ell L) →
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin w) (Fin w) ℂ, Measurable D →
      (μ.prod (Measure.pi (fun i : Fin w => Measure.pi (fun k => (laws (tags i k)).law)))).real
        {z | ∃ j : Fin w, q₀ ≤ j.val ∧
          matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) (w - j.val - 1) <
            c * j.val / w} ≤ min 1 (3 * (w : ℝ) ^ 2 * Real.exp (-c * q₀)) := by
  obtain ⟨c, hc, hTail⟩ := finite_family_complex_intermediate_singular_with_outside
    (Ω := Ω) laws hell hL
  refine ⟨c, hc, ?_⟩
  intro w q₀ hw hq₀ tags θ hθ μ hμ D hD
  letI : IsProbabilityMeasure μ := hμ
  let ν := μ.prod (Measure.pi (fun i : Fin w => Measure.pi (fun k => (laws (tags i k)).law)))
  let E := fun j : Fin w => {z : Ω × (Fin w → Fin w → ℂ) | q₀ ≤ j.val ∧
    matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) (w - j.val - 1) < c * j.val / w}
  have hEach (j : Fin w) : ν.real (E j) ≤ 3 * w * Real.exp (-c * q₀) := by
    by_cases hj : q₀ ≤ j.val
    · have hEq : E j = {z : Ω × (Fin w → Fin w → ℂ) |
          matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) (w - j.val - 1) <
            c * j.val / w} := by ext z; simp only [E, Set.mem_ofPred_eq, hj, true_and]
      rw [hEq]
      apply (hTail w j.val hw (by omega) j.isLt tags θ hθ μ hμ D hD).trans
      apply (min_le_right _ _).trans
      have hExp : Real.exp (-c * j.val) ≤ Real.exp (-c * q₀) := by
        apply Real.exp_le_exp.mpr
        have hjR : (q₀ : ℝ) ≤ j.val := by exact_mod_cast hj
        nlinarith
      exact mul_le_mul_of_nonneg_left hExp (by positivity)
    · have hEq : E j = ∅ := by ext z; simp only [E, Set.mem_ofPred_eq, hj, false_and, Set.mem_empty_iff_false]
      rw [hEq, measureReal_empty]
      positivity
  apply le_min (measureReal_le_one (μ := ν))
  change ν.real {z | ∃ j, z ∈ E j} ≤ _
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le E).trans
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hEach j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  nlinarith

end PeriodicBands
