module

public import PeriodicBands.ComplexFiniteFamilyLeastSingular
public import PeriodicBands.MatrixSingularContinuity
public import PeriodicBands.ProductEventFailureBudget

/-! # The original-law least singular estimate with independent outside data

The fresh square retains its original nonidentical product law. The
deformation is an arbitrary measurable function of the outside data; its
polynomial norm exception is charged once to the resulting probability.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_complex_least_singular_with_outside
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → CenteredUnitLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Measurable D →
      (μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) n <
          1 / ((n + 1 : ℕ) : ℝ) ^ (2 * A + 8)} ≤
        min 1 (μ.real {ω | ((n + 1 : ℕ) : ℝ) ^ A < ‖D ω‖} +
          K * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ))) := by
  obtain ⟨K, hK, hTail⟩ := finite_family_complex_least_singular_nat_polynomial laws hell hL A
  refine ⟨K, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ μ hμ D hD
  letI : IsProbabilityMeasure μ := hμ
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  let Bad : Set Ω := {ω | ((n + 1 : ℕ) : ℝ) ^ A < ‖D ω‖}
  let E : Set (Ω × (Fin (n + 1) → Fin (n + 1) → ℂ)) :=
    {z | matrixSingularValues (complexRectangularNoise θ z.2 + D z.1) n <
      1 / ((n + 1 : ℕ) : ℝ) ^ (2 * A + 8)}
  have hNoise : Continuous (complexRectangularNoise θ) := by unfold complexRectangularNoise; fun_prop
  have hMatrix : Measurable (fun z : Ω × (Fin (n + 1) → Fin (n + 1) → ℂ) =>
      complexRectangularNoise θ z.2 + D z.1) :=
    (hNoise.measurable.comp measurable_snd).add (hD.comp measurable_fst)
  have hE : MeasurableSet E := matrix_singular_lower_event_measurableSet _ hMatrix n _
  have hBad : MeasurableSet Bad := measurableSet_lt measurable_const hD.norm
  have hw : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hp : 0 ≤ K * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
      Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ)) := by
    have hLog := Real.log_nonneg hw
    positivity
  apply le_min (measureReal_le_one (μ := μ.prod ν))
  apply product_event_real_le_bad_plus_bound μ ν hE hBad hp
  intro ω hω
  have hNorm : ‖D ω‖ ≤ ((n + 1 : ℕ) : ℝ) ^ A := le_of_not_gt hω
  exact (hTail tags θ hθ (D ω) hNorm).trans (min_le_right _ _)

end PeriodicBands
