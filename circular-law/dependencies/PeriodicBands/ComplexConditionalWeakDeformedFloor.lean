module

public import PeriodicBands.ComplexWeakDeformedFloor
public import PeriodicBands.MatrixSingularContinuity
public import PeriodicBands.ProductEventSections
public import PeriodicBands.ComplexNoisePolynomialCutoff

/-! # The weak floor survives an arbitrary independent measurable deformation -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_complex_weak_deformed_floor_with_outside
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → CenteredUnitLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Measurable D →
      (μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) n <
          δ / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt (n + 1 : ℕ) *
            (1 + ‖D z.1‖ + ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2)} ≤
        min 1 (K / Real.sqrt (n + 1 : ℕ)) := by
  obtain ⟨δ, K, hδ, hK, hTail⟩ := finite_family_complex_weak_deformed_floor laws hell hL
  refine ⟨δ, K, hδ, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ μ hμ D hD
  letI : IsProbabilityMeasure μ := hμ
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  let E : Set (Ω × (Fin (n + 1) → Fin (n + 1) → ℂ)) :=
    {z | matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) n <
      δ / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt (n + 1 : ℕ) *
        (1 + ‖D z.1‖ + ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2)}
  have hMatrix : Measurable (fun z : Ω × (Fin (n + 1) → Fin (n + 1) → ℂ) =>
      complexRectangularNoise θ z.2 + D z.1) :=
    ((complex_rectangular_noise_continuous θ).measurable.comp measurable_snd).add
      (hD.comp measurable_fst)
  have hCut : Measurable (fun z : Ω × (Fin (n + 1) → Fin (n + 1) → ℂ) =>
      δ / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt (n + 1 : ℕ) *
        (1 + ‖D z.1‖ + ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2)) := by
    fun_prop
  have hE : MeasurableSet E := measurableSet_lt ((matrix_singular_measurable n).comp hMatrix) hCut
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ ω, ν.real {x | (ω, x) ∈ E} ≤ min 1 (K / Real.sqrt (n + 1 : ℕ)) :=
    fun ω => hTail tags θ hθ (D ω)
  have h := integral_mono (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

end PeriodicBands
