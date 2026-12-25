module

public import PeriodicBands.ConditionalInverseNorm

public import PeriodicBands.ComplexConditionalLeastSingular
public import PeriodicBands.LeastSingularInverseNorm

/-! # Original-law polynomial invertibility with outside deformation -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_complex_polynomial_inverse_with_outside
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → CenteredUnitLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Measurable D →
      (μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | ¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
          ((n + 1 : ℕ) : ℝ) ^ (2 * A + 8) < ‖(complexRectangularNoise θ z.2 + D z.1)⁻¹‖} ≤
        min 1 (μ.real {ω | ((n + 1 : ℕ) : ℝ) ^ A < ‖D ω‖} +
          K * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ))) := by
  obtain ⟨K, hK, hTail⟩ := finite_family_complex_least_singular_with_outside
    (Ω := Ω) laws hell hL A
  refine ⟨K, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ μ hμ D hD
  letI : IsProbabilityMeasure μ := hμ
  let ν := μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))
  have hw : 0 < n + 1 := by omega
  have hwR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hw
  have hSub := square_inverse_failure_subset_singular_event hw
    (fun z : Ω × (Fin (n + 1) → Fin (n + 1) → ℂ) => complexRectangularNoise θ z.2 + D z.1)
    (by positivity : 0 < 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * A + 8))
  simp only [one_div_one_div, Nat.add_sub_cancel] at hSub
  exact (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
    (hTail tags θ hθ μ hμ D hD)

end PeriodicBands
