module

public import PeriodicBands.ComplexCoefficientProfileAssembly

/-! # C.10 for actual variance-profile matrices under their exact original product laws -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem coefficientBlock_failure_probability_eq {F : Type*} (laws : F → CenteredUnitLaw) {M : ℕ}
    (hM : 0 < M) (v : ℕ → ℕ) (r a d : ℕ) (K₀ : ℝ) (e : VariableBlockIndex v r ≃ Fin M)
    (τ : Fin M → Fin M → F) (f₀ : F) (K : Matrix (Fin M) (Fin M) ℂ) (D : Matrix (Fin M) (Fin M) ℂ) :
    (complexFlatEntryMeasure (fun p => laws (τ p.1 p.2))).real
      {x | complexCoefficientProfileMatrix K D x ∈ FiniteMatrixSpectralFailure v r a d K₀ e} =
    (finiteComplexArrayLaw laws (fun i j => laws (τ i j)) v (profileBlockTags v r e τ f₀) r e).real
      {x | finiteComplexMatrix v (coefficientBlockDiagonalWeights v r e K) (coefficientBlockOutsideWeights v r e K) D r e x ∈
        FiniteMatrixSpectralFailure v r a d K₀ e} := by
  have hMP := coefficientBlock_curry_measurePreserving laws v r e τ f₀
  have hMeas := (finiteComplexMatrix_measurable v (coefficientBlockDiagonalWeights v r e K)
    (coefficientBlockOutsideWeights v r e K) D r e) (finiteMatrixSpectralFailure_measurableSet v r a d K₀ e)
  have h := congrArg ENNReal.toReal (hMP.measure_preimage hMeas.nullMeasurableSet)
  have hSet : Function.curry ⁻¹'
      ((finiteComplexMatrix v (coefficientBlockDiagonalWeights v r e K) (coefficientBlockOutsideWeights v r e K) D r e) ⁻¹'
        FiniteMatrixSpectralFailure v r a d K₀ e) =
      {x | complexCoefficientProfileMatrix K D x ∈ FiniteMatrixSpectralFailure v r a d K₀ e} := by
    ext x
    change finiteComplexMatrix v (coefficientBlockDiagonalWeights v r e K) (coefficientBlockOutsideWeights v r e K) D r e
      (Function.curry x) ∈ FiniteMatrixSpectralFailure v r a d K₀ e ↔ _
    rw [coefficientBlock_complex_matrix hM, Function.uncurry_curry]
    rfl
  rw [hSet] at h
  exact h

theorem finite_family_complex_coefficient_profile_C10
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (R : ℕ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, variableBlockDimension v r = M → (∀ k < r, M ≤ R * v k) →
      ∀ e : VariableBlockIndex v r ≃ Fin M, ∀ τ : Fin M → Fin M → F,
      ∀ K : Matrix (Fin M) (Fin M) ℂ,
      (∀ k : ℕ, ∀ hk : k < r, ∀ i j : Fin (v k),
        ‖coefficientAmbientWeights K (e (variableBlockInclusion v r k hk i))
          (e (variableBlockInclusion v r k hk j))‖ ∈ Set.Icc ell L) →
      ∀ B C : ℝ, (∑ i, ∑ j, ‖K i j‖ ^ 2) ≤ B * M → 0 ≤ C →
      ∀ D : Matrix (Fin M) (Fin M) ℂ, ‖D‖ ≤ C →
      (complexFlatEntryMeasure (fun p => laws (τ p.1 p.2))).real
        {x | complexCoefficientProfileMatrix K D x ∈ FiniteMatrixSpectralFailure v r
          (variableInverseExponent r) (5 ^ r) (coarsePowerQuantileConstant c r) e} ≤
        min 1 (2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  obtain ⟨c, hc, hBounds⟩ := finite_family_complex_array_arbitrary_blocks_C10 laws hell hL R hR
  refine ⟨c, hc, ?_⟩
  intro r
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with M hTail hM
  intro v hDim hAspect e τ K hDiag B C hTotal hC D hD
  let f₀ : F := Classical.choice inferInstance
  have hθ : ∀ k < r, ∀ i j, ‖coefficientBlockDiagonalWeights v r e K k i j‖ ∈ Set.Icc ell L := by
    intro k hk i j
    rw [coefficientBlockDiagonalWeights, variableDiagonalData_apply v r k hk]
    exact hDiag k hk i j
  have hVariance : (∑ i, ∑ j, ‖coefficientBlockOutsideWeights v r e K i j‖ ^ 2 / M) ≤ B * M :=
    (coefficientBlock_outside_variance_bound (by omega) v r e K).trans hTotal
  rw [coefficientBlock_failure_probability_eq laws (by omega) v r _ _ _ e τ f₀ K D]
  exact hTail v hDim hAspect e (profileBlockTags v r e τ f₀) (coefficientBlockDiagonalWeights v r e K)
    hθ (fun i j => laws (τ i j)) (coefficientBlockOutsideWeights v r e K)
    (coefficientBlockOutsideWeights_zero v r e K) B C hVariance hC D hD

end PeriodicBands
