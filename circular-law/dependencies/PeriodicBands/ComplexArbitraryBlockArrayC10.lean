module

public import PeriodicBands.ComplexAmbientC10Energy
public import PeriodicBands.FiniteComplexScaleIntegrability

/-! # C.10 for the original array and any physical coarse-block equivalence -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem finite_family_complex_array_arbitrary_blocks_C10
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (R : ℕ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, variableBlockDimension v r = M → (∀ k < r, M ≤ R * v k) →
      ∀ e : VariableBlockIndex v r ≃ Fin M,
      ∀ tags : (k : ℕ) → Fin (v k) → Fin (v k) → F,
      ∀ θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ,
      (∀ k < r, ∀ i j, ‖θ k i j‖ ∈ Set.Icc ell L) →
      ∀ outsideLaws : Fin M → Fin M → CenteredUnitLaw, ∀ η : Fin M → Fin M → ℂ,
      ComplexVariableDiagonalWeightsZero v η r e.toEmbedding →
      ∀ B C : ℝ, (∑ i, ∑ j, ‖η i j‖ ^ 2 / M) ≤ B * M → 0 ≤ C →
      ∀ D : Matrix (Fin M) (Fin M) ℂ, ‖D‖ ≤ C →
      (finiteComplexArrayLaw laws outsideLaws v tags r e).real
        {x | finiteComplexMatrix v θ η D r e x ∈ FiniteMatrixSpectralFailure v r
          (variableInverseExponent r) (5 ^ r) (coarsePowerQuantileConstant c r) e} ≤
        min 1 (2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) := by
  obtain ⟨c, hc, hBounds⟩ := finite_family_complex_ambient_C10_energy laws hell hL R hR
  refine ⟨c, hc, ?_⟩
  intro r
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds r
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with M hTail hM
  intro v hDim hAspect e tags θ hθ outsideLaws η hZero B C hVariance hC D hD
  let μ := Measure.pi (fun i => Measure.pi (fun j => (outsideLaws i j).law))
  let off := complexVariableRawOutsideData M v r e.toEmbedding η D
  let E := VariableMatrixSpectralFailure v r M (variableInverseExponent r) (5 ^ r) (coarsePowerQuantileConstant c r)
  have hPos : ∀ k < r, 0 < v k := by
    intro k hk
    by_contra h
    have hv : v k = 0 := by omega
    have hAsp := hAspect k hk
    rw [hv, Nat.mul_zero] at hAsp
    omega
  have hEnergy (x : Fin M → Fin M → ℂ) : variableOutsideEnergy v r (off x) =
      ∑ i, ∑ j, ‖(ambientComplexWeightedMatrix M η x + D) i j‖ ^ 2 := by
    dsimp only [off, complexVariableRawOutsideData]
    rw [variableOutsideDataOfMatrix_energy]
    simpa only [Matrix.submatrix_apply, Equiv.coe_toEmbedding] using!
      matrix_entry_energy_equiv e (ambientComplexWeightedMatrix M η x + D)
  have hOff : Measurable off :=
    (variableOutsideDataOfMatrix_measurable v r).comp
      ((matrix_submatrix_measurable e e).comp (by
        have hCont : Continuous (fun x : Fin M → Fin M → ℂ => ambientComplexWeightedMatrix M η x + D) := by
          unfold ambientComplexWeightedMatrix
          fun_prop
        exact hCont.measurable))
  have hInt : Integrable (fun x => variableOutsideEnergy v r (off x)) μ := by
    simpa only [hEnergy] using! complex_shifted_energy_integrable outsideLaws η D
  have hMean : (∫ x, variableOutsideEnergy v r (off x) ∂μ) ≤ (2 * (B + C ^ 2)) * M := by
    simp only [hEnergy]
    apply (complex_shifted_energy_expectation_of_total_variance outsideLaws η D hVariance hC hD).trans_eq
    ring
  have hRaw := hTail v hDim hAspect tags θ hθ (Fin M → Fin M → ℂ) μ inferInstance off hOff hInt
    (2 * (B + C ^ 2)) hMean
  have hFlatEq := complex_variable_matrix_event_probability_eq_flat laws outsideLaws M (by omega) v tags θ η D r
    e.toEmbedding hZero hPos E (variableMatrixSpectralFailure_measurableSet v r M _ _ _)
  have hFiniteEq := finite_complex_matrix_event_probability_eq laws outsideLaws v tags θ η D r e E
    (variableMatrixSpectralFailure_measurableSet v r M _ _ _)
  change (finiteComplexArrayLaw laws outsideLaws v tags r e).real
    {x | (finiteComplexMatrix v θ η D r e x).submatrix e e ∈ E} ≤ _
  rw [hFiniteEq]
  unfold complexFlatVariableLaw
  rw [← hFlatEq]
  apply hRaw.trans_eq
  congr 2
  ring

end PeriodicBands
