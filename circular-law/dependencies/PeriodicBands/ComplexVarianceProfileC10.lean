module

public import PeriodicBands.ComplexCoefficientProfileC10
public import PeriodicBands.ComplexOrderedCompletionCoefficients
public import PeriodicBands.MatchingGaussianCoefficients

/-! # C.10 for actual variance-profile matrices under their exact original product laws -/

@[expose] public section
noncomputable section
open MeasureTheory Filter EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem finite_family_complex_variance_profile_C10
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (R : ℕ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, variableBlockDimension v r = M → (∀ k < r, M ≤ R * v k) →
      ∀ e : VariableBlockIndex v r ≃ Fin M, ∀ τ : Fin M → Fin M → F,
      ∀ S : Matrix (Fin M) (Fin M) ℝ, (∀ i j, 0 ≤ S i j) →
      (∀ k : ℕ, ∀ hk : k < r, ∀ i j : Fin (v k),
        profileAmbientWeights S (e (variableBlockInclusion v r k hk i))
          (e (variableBlockInclusion v r k hk j)) ∈ Set.Icc ell L) →
      ∀ B C : ℝ, (∑ i, ∑ j, S i j) ≤ B * M → 0 ≤ C →
      ∀ D : Matrix (Fin M) (Fin M) ℂ, ‖D‖ ≤ C →
      (complexFlatEntryMeasure (fun p => laws (τ p.1 p.2))).real
        {x | complexVarianceProfileMatrix S D x ∈ FiniteMatrixSpectralFailure v r
          (variableInverseExponent r) (5 ^ r) (coarsePowerQuantileConstant c r) e} ≤
        min 1 (2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  obtain ⟨c, hc, hBounds⟩ := finite_family_complex_coefficient_profile_C10 laws hell hL R hR
  refine ⟨c, hc, ?_⟩
  intro r
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail] with M hTail
  intro v hDim hAspect e τ S hS hDiag B C hTotal hC D hD
  have hNoise : (fun i j => ‖gaussianVarianceCoefficient S i j‖ ^ 2) = S :=
    funext (fun i => funext (fun j => gaussian_variance_coefficient_norm S hS i j))
  have hAmbient (i j : Fin M) : ‖coefficientAmbientWeights (gaussianVarianceCoefficient S) i j‖ =
      profileAmbientWeights S i j := by
    rw [coefficient_ambient_norm_eq_profile, hNoise]
  have h := hTail v hDim hAspect e τ (gaussianVarianceCoefficient S)
    (fun k hk i j => by rw [hAmbient]; exact hDiag k hk i j) B C
    (by simpa only [gaussian_variance_coefficient_norm S hS] using hTotal) hC D hD
  exact h

end PeriodicBands
