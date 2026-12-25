module

public import PeriodicBands.WeakInverseRelativeVolumeBudget
public import PeriodicBands.ComplexWeakInverseGraphVolume

/-! # Relative inverse-volume control on any prescribed outside event

The outside event only imposes the residual norm budget. It need not be
independent of that residual; both precede the still independent square.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix EllipticLaw.Section4
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem finite_family_complex_relative_inverse_volume_with_outside
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → CenteredUnitLaw) {ell L H : ℝ} (hell : 0 < ell) (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ C₀ C₁ K : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℂ, (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) →
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Measurable D →
      ∀ A : ℝ, 0 ≤ A → ∀ Good : Set Ω,
      (∀ ω ∈ Good, Real.log (1 + ‖D ω‖) ≤
        H * (1 + Real.log (n + 1 : ℕ)) + A / (n + 1 : ℕ)) →
      (μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | z.1 ∈ Good ∧ (¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
          C₀ * (n + 1 : ℕ) + C₁ * (1 + Real.log (n + 1 : ℕ)) / (n + 1 : ℕ) * A <
            graphLogVolume (complexRectangularNoise θ z.2 + D z.1)⁻¹)} ≤
        min 1 (K / Real.sqrt (n + 1 : ℕ)) := by
  obtain ⟨δ, K, c, hδ, hK, hc, hTail⟩ :=
    finite_family_complex_weak_inverse_volume_with_outside (Ω := Ω) laws hell hL
  refine ⟨weakInverseRelativeVolumeConstant δ c H, 2 * (3 + 4 / c), K + 3,
    weak_inverse_relative_volume_constant_pos hδ hc hH, by positivity, by positivity, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ μ hμ D hD A hA Good hGood
  letI : IsProbabilityMeasure μ := hμ
  let ν := μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))
  let q := logarithmicSingularCutoff c (n + 1)
  have hRaw := hTail q (logarithmic_singular_cutoff_ge_two c (n + 1)) tags θ hθ μ hμ D hD
  have hSub : {z : Ω × (Fin (n + 1) → Fin (n + 1) → ℂ) | z.1 ∈ Good ∧
      (¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
        weakInverseRelativeVolumeConstant δ c H * (n + 1 : ℕ) +
          2 * (3 + 4 / c) * (1 + Real.log (n + 1 : ℕ)) / (n + 1 : ℕ) * A <
          graphLogVolume (complexRectangularNoise θ z.2 + D z.1)⁻¹)} ⊆
      {z | ¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
        weakFloorInverseVolumeBudget δ c q (D z.1) <
          graphLogVolume (complexRectangularNoise θ z.2 + D z.1)⁻¹} := by
    intro z hz
    rcases hz.2 with hSingular | hLarge
    · exact Or.inl hSingular
    · exact Or.inr (lt_of_le_of_lt
        (weak_inverse_volume_relative_budget (by omega : 0 < n + 1) hδ hc hH hA (D z.1)
          (hGood z.1 hz.1)) hLarge)
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  apply hRaw.trans
  apply min_le_min le_rfl
  calc
    _ ≤ K / Real.sqrt (n + 1 : ℕ) + 3 / Real.sqrt (n + 1 : ℕ) :=
      add_le_add le_rfl (logarithmic_singular_quantile_failure hc (by omega : 0 < n + 1))
    _ = _ := by ring

end PeriodicBands
