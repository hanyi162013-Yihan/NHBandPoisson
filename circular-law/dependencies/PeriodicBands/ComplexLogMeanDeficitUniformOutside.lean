module

public import PeriodicBands.ComplexLogMeanDeficitSquare
public import PeriodicBands.ProductEventSections

/-! # Common-center square failures remain uniform after any independent measurable exterior -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw.Section4
open scoped Topology Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem complex_square_mean_deficit_product_bound {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → Matrix (Fin w) (Fin w) ℂ) (hD : Measurable D)
    (k ε p : ℝ)
    (hPoint : ∀ Q : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real
        {x | ¬IsUnit (complexRectangularNoise θ x + Q) ∨
          k + ε * graphLogVolume Q < complexDenseSquareLogMean θ Q - Real.log ‖(complexRectangularNoise θ x + Q).det‖} ≤ p) :
    (μ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))).real
      {q | ¬IsUnit (complexRectangularNoise θ q.2 + D q.1) ∨
        k + ε * graphLogVolume (D q.1) <
          complexDenseSquareLogMean θ (D q.1) - Real.log ‖(complexRectangularNoise θ q.2 + D q.1).det‖} ≤ p := by
  let ν := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  have hE := complex_square_mean_deficit_measurableSet θ D hD k ε
  rw [product_event_real_eq_integral_sections μ ν hE]
  have h := integral_mono (section_probability_integrable μ ν hE) (integrable_const p)
    (fun q => hPoint (D q))
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem finite_family_complex_log_mean_deficit_square_uniform_outside
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℕ in atTop,
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℂ,
      (∀ i j, ‖θ i j‖ ∈ Set.Icc ell U) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ D : Ω → Matrix (Fin w) (Fin w) ℂ, Measurable D →
      (μ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {q | ¬IsUnit (complexRectangularNoise θ q.2 + D q.1) ∨
          C * w + C * (1 + Real.log w) / w * graphLogVolume (D q.1) <
            complexDenseSquareLogMean θ (D q.1) - Real.log ‖(complexRectangularNoise θ q.2 + D q.1).det‖} ≤
        min 1 (C / Real.sqrt w) := by
  obtain ⟨C, hC, hFixed⟩ := finite_family_complex_log_mean_deficit_square laws hell hU
  refine ⟨C, hC, ?_⟩
  filter_upwards [hFixed] with w hFixed
  intro tags θ hθ Ω mΩ μ hμ D hD
  exact complex_square_mean_deficit_product_bound (fun i j => laws (tags i j)) θ μ D hD
    (C * w) (C * (1 + Real.log w) / w) (min 1 (C / Real.sqrt w)) (fun Q => hFixed tags θ hθ Q)

end PeriodicBands
