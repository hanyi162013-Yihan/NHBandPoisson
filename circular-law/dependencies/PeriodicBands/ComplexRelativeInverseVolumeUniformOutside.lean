module

public import PeriodicBands.ComplexConditionalRelativeInverseVolume
public import PeriodicBands.RelativeInverseVolumeUniformOutside
public import PeriodicBands.ConditionalDeterminantTail

/-! # Relative inverse-volume constants chosen before every outside probability space -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix EllipticLaw.Section4
open scoped Matrix.Norms.L2Operator
universe u
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem finite_family_complex_relative_inverse_volume_deterministic
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L H : ℝ} (hell : 0 < ell) (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ C₀ C₁ K : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ∀ A : ℝ, 0 ≤ A →
      Real.log (1 + ‖D‖) ≤ H * (1 + Real.log (n + 1 : ℕ)) + A / (n + 1 : ℕ) →
      (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | ¬IsUnit (complexRectangularNoise θ x + D) ∨
          C₀ * (n + 1 : ℕ) + C₁ * (1 + Real.log (n + 1 : ℕ)) / (n + 1 : ℕ) * A <
            graphLogVolume (complexRectangularNoise θ x + D)⁻¹} ≤
        min 1 (K / Real.sqrt (n + 1 : ℕ)) := by
  obtain ⟨C₀, C₁, K, hC₀, hC₁, hK, hTail⟩ :=
    finite_family_complex_relative_inverse_volume_with_outside (Ω := Unit) laws hell hL hH
  refine ⟨C₀, C₁, K, hC₀, hC₁, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ D A hA hD
  let μ : Measure Unit := Measure.dirac ()
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  let E := {x : Fin (n + 1) → Fin (n + 1) → ℂ | ¬IsUnit (complexRectangularNoise θ x + D) ∨
    C₀ * (n + 1 : ℕ) + C₁ * (1 + Real.log (n + 1 : ℕ)) / (n + 1 : ℕ) * A <
      graphLogVolume (complexRectangularNoise θ x + D)⁻¹}
  have hMatrix : Measurable (fun x : Fin (n + 1) → Fin (n + 1) → ℂ => complexRectangularNoise θ x + D) :=
    (complex_rectangular_noise_continuous θ).measurable.add measurable_const
  have hE : MeasurableSet E := matrix_inverse_graph_volume_failure_measurableSet _ hMatrix _
  have hSource := hTail tags θ hθ μ inferInstance (fun _ : Unit => D) measurable_const A hA
    Set.univ (fun _ _ => hD)
  have hSource' : (μ.prod ν).real ((Prod.snd : Unit × (Fin (n + 1) → Fin (n + 1) → ℂ) → _) ⁻¹' E) ≤
      min 1 (K / Real.sqrt (n + 1 : ℕ)) := by
    simpa only [E, Set.preimage_setOf_eq, Set.mem_univ, true_and] using hSource
  have hMP : MeasurePreserving (Prod.snd : Unit × (Fin (n + 1) → Fin (n + 1) → ℂ) → _)
      (μ.prod ν) ν := measurePreserving_snd
  have hEq : (μ.prod ν).real (Prod.snd ⁻¹' E) = ν.real E :=
    congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  rw [hEq] at hSource'
  exact hSource'

theorem finite_family_complex_relative_inverse_volume_uniform_outside
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L H : ℝ} (hell : 0 < ell) (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ C₀ C₁ K : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω],
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Measurable D →
      ∀ A : ℝ, 0 ≤ A → ∀ Good : Set Ω, MeasurableSet Good →
      (∀ ω ∈ Good, Real.log (1 + ‖D ω‖) ≤
        H * (1 + Real.log (n + 1 : ℕ)) + A / (n + 1 : ℕ)) →
      (μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | z.1 ∈ Good ∧ (¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
          C₀ * (n + 1 : ℕ) + C₁ * (1 + Real.log (n + 1 : ℕ)) / (n + 1 : ℕ) * A <
            graphLogVolume (complexRectangularNoise θ z.2 + D z.1)⁻¹)} ≤
        min 1 (K / Real.sqrt (n + 1 : ℕ)) := by
  obtain ⟨C₀, C₁, K, hC₀, hC₁, hK, hTail⟩ :=
    finite_family_complex_relative_inverse_volume_deterministic laws hell hL hH
  refine ⟨C₀, C₁, K, hC₀, hC₁, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro Ω _ tags θ hθ μ hμ D hD A hA Good hGood hBound
  letI : IsProbabilityMeasure μ := hμ
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  let E : Set (Ω × (Fin (n + 1) → Fin (n + 1) → ℂ)) :=
    {z | z.1 ∈ Good ∧ (¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
      C₀ * (n + 1 : ℕ) + C₁ * (1 + Real.log (n + 1 : ℕ)) / (n + 1 : ℕ) * A <
        graphLogVolume (complexRectangularNoise θ z.2 + D z.1)⁻¹)}
  have hMatrix : Measurable (fun z : Ω × (Fin (n + 1) → Fin (n + 1) → ℂ) =>
      complexRectangularNoise θ z.2 + D z.1) :=
    ((complex_rectangular_noise_continuous θ).measurable.comp measurable_snd).add (hD.comp measurable_fst)
  have hE : MeasurableSet E := (hGood.preimage measurable_fst).inter
    (matrix_inverse_graph_volume_failure_measurableSet _ hMatrix _)
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ ω, ν.real {x | (ω, x) ∈ E} ≤ min 1 (K / Real.sqrt (n + 1 : ℕ)) := by
    intro ω
    by_cases hω : ω ∈ Good
    · simpa only [E, Set.mem_setOf_eq, hω, true_and] using hTail tags θ hθ (D ω) A hA (hBound ω hω)
    · have hEmpty : {x | (ω, x) ∈ E} = ∅ := by ext x; simp [E, hω]
      rw [hEmpty, measureReal_empty]
      exact le_min (by norm_num) (by positivity)
  have h := integral_mono (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

end PeriodicBands
