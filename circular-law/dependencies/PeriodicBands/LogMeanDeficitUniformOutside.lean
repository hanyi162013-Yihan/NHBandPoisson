module

public import PeriodicBands.OriginalLogMeanDeficitSquare
public import PeriodicBands.ProductEventSections

/-! # Common-center square failures remain uniform after any independent measurable exterior -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem original_square_mean_deficit_product_bound {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (laws : Fin w → Fin w → RealEntryLaw) (θ : Fin w → Fin w → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → Matrix (Fin w) (Fin w) ℂ) (hD : Measurable D)
    (k ε p : ℝ)
    (hPoint : ∀ Q : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real
        {x | ¬IsUnit (originalRectangularNoise θ x + Q) ∨
          k + ε * graphLogVolume Q < denseSquareLogMean θ Q - Real.log ‖(originalRectangularNoise θ x + Q).det‖} ≤ p) :
    (μ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))).real
      {q | ¬IsUnit (originalRectangularNoise θ q.2 + D q.1) ∨
        k + ε * graphLogVolume (D q.1) <
          denseSquareLogMean θ (D q.1) - Real.log ‖(originalRectangularNoise θ q.2 + D q.1).det‖} ≤ p := by
  let ν := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  have hE := original_square_mean_deficit_measurableSet θ D hD k ε
  rw [product_event_real_eq_integral_sections μ ν hE]
  have h := integral_mono (section_probability_integrable μ ν hE) (integrable_const p)
    (fun q => hPoint (D q))
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem finite_family_original_log_mean_deficit_square_uniform_outside
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℕ in atTop,
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℝ,
      (∀ i j, θ i j ∈ Set.Icc ell U) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ D : Ω → Matrix (Fin w) (Fin w) ℂ, Measurable D →
      (μ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {q | ¬IsUnit (originalRectangularNoise θ q.2 + D q.1) ∨
          C * w + C * (1 + Real.log w) / w * graphLogVolume (D q.1) <
            denseSquareLogMean θ (D q.1) - Real.log ‖(originalRectangularNoise θ q.2 + D q.1).det‖} ≤
        min 1 (C / Real.sqrt w) := by
  obtain ⟨C, hC, hFixed⟩ := finite_family_original_log_mean_deficit_square laws hell hU
  refine ⟨C, hC, ?_⟩
  filter_upwards [hFixed] with w hFixed
  intro tags θ hθ Ω mΩ μ hμ D hD
  exact original_square_mean_deficit_product_bound (fun i j => laws (tags i j)) θ μ D hD
    (C * w) (C * (1 + Real.log w) / w) (min 1 (C / Real.sqrt w)) (fun Q => hFixed tags θ hθ Q)

end PeriodicBands
