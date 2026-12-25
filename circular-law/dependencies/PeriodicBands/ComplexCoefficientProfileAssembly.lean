module

public import PeriodicBands.ComplexVariableBlockAssembly
public import PeriodicBands.ProfileBlockAssembly
public import PeriodicBands.ComplexArbitraryBlockArrayC10
public import PeriodicBands.ComplexCoefficientMatrixComparison

/-! # Exact C.10 decomposition of an actual variance profile and original law pattern -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def coefficientAmbientWeights {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j => (Real.sqrt (M : ℝ) : ℂ) * K i j

def coefficientBlockOutsideWeights {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (K : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j => if variableBlockNumber v r (e.symm i) = variableBlockNumber v r (e.symm j)
    then 0 else coefficientAmbientWeights K i j

def coefficientBlockDiagonalWeights {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (K : Matrix (Fin M) (Fin M) ℂ) :
    (k : ℕ) → Fin (v k) → Fin (v k) → ℂ :=
  variableDiagonalData v r ((coefficientAmbientWeights K).submatrix e e) 0

theorem coefficientBlockOutsideWeights_zero {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (K : Matrix (Fin M) (Fin M) ℂ) :
    ComplexVariableDiagonalWeightsZero v (coefficientBlockOutsideWeights v r e K) r e.toEmbedding := by
  apply complex_variable_diagonal_weights_zero_of_blocks
  intro k hk i j
  simp only [coefficientBlockOutsideWeights, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
    variableBlockNumber_inclusion v r k hk, if_true]

theorem coefficientBlock_weights_assembled {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (K : Matrix (Fin M) (Fin M) ℂ) :
    complexVariableFlatWeights v (coefficientBlockDiagonalWeights v r e K) (coefficientBlockOutsideWeights v r e K)
      r e.toEmbedding = (coefficientAmbientWeights K).submatrix e e := by
  apply complex_variable_flat_weights_eq_of_blocks
  · intro k hk i j
    exact variableDiagonalData_apply v r k hk _ 0 i j
  · intro i j hij
    simp only [coefficientBlockOutsideWeights, Equiv.coe_toEmbedding, Equiv.symm_apply_apply, if_neg hij]

theorem coefficientBlock_complex_matrix {M : ℕ} (hM : 0 < M) (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (K : Matrix (Fin M) (Fin M) ℂ)
    (D : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → Fin M → ℂ) :
    finiteComplexMatrix v (coefficientBlockDiagonalWeights v r e K) (coefficientBlockOutsideWeights v r e K) D r e x =
      complexCoefficientProfileMatrix K D (Function.uncurry x) := by
  have hRoot : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hM : (0 : ℝ) < M)).ne'
  unfold finiteComplexMatrix
  rw [coefficientBlock_weights_assembled]
  ext i j
  simp only [Matrix.add_apply, ambientComplexWeightedMatrix, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    coefficientAmbientWeights, complexCoefficientProfileMatrix, Function.uncurry_apply_pair]
  congr 2
  field_simp <;> ring

theorem coefficientBlock_complex_entry_law {F : Type*} (laws : F → CenteredUnitLaw) {M : ℕ}
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (τ : Fin M → Fin M → F) (f₀ : F) (i j : Fin M) :
    finiteComplexEntryLaw laws (fun a b => laws (τ a b)) v (profileBlockTags v r e τ f₀) r e i j =
      laws (τ i j) := by
  unfold finiteComplexEntryLaw
  have hDiag : ∀ k : ℕ, ∀ hk : k < r, ∀ i j : Fin (v k), profileBlockTags v r e τ f₀ k i j =
      τ (e (variableBlockInclusion v r k hk i)) (e (variableBlockInclusion v r k hk j)) := by
    intro k hk i j
    exact variableDiagonalData_apply v r k hk _ f₀ i j
  rw [complex_variable_flat_entry_law_eq_of_blocks laws v r e.toEmbedding τ _ hDiag]
  simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]

theorem coefficientBlock_complex_array_law {F : Type*} (laws : F → CenteredUnitLaw) {M : ℕ}
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (τ : Fin M → Fin M → F) (f₀ : F) :
    finiteComplexArrayLaw laws (fun a b => laws (τ a b)) v (profileBlockTags v r e τ f₀) r e =
      Measure.pi (fun i => Measure.pi (fun j => (laws (τ i j)).law)) := by
  unfold finiteComplexArrayLaw
  simp only [coefficientBlock_complex_entry_law]

theorem coefficientBlock_curry_measurePreserving {F : Type*} (laws : F → CenteredUnitLaw) {M : ℕ}
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (τ : Fin M → Fin M → F) (f₀ : F) :
    MeasurePreserving (Function.curry : (Fin M × Fin M → ℂ) → (Fin M → Fin M → ℂ))
      (complexFlatEntryMeasure (fun p => laws (τ p.1 p.2)))
      (finiteComplexArrayLaw laws (fun a b => laws (τ a b)) v (profileBlockTags v r e τ f₀) r e) := by
  rw [coefficientBlock_complex_array_law]
  have hUnc : MeasurePreserving (MeasurableEquiv.curry (Fin M) (Fin M) ℂ).symm
      (Measure.pi (fun i => Measure.pi (fun j => (laws (τ i j)).law)))
      (complexFlatEntryMeasure (fun p => laws (τ p.1 p.2))) := by
    simpa only [MeasurableEquiv.coe_curry_symm] using!
      independent_rows_uncurry_measurePreserving (fun p : Fin M × Fin M => (laws (τ p.1 p.2)).law)
  exact hUnc.symm

theorem coefficientAmbientWeights_variance {M : ℕ} (hM : 0 < M)
    (K : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) :
    ‖coefficientAmbientWeights K i j‖ ^ 2 / M = ‖K i j‖ ^ 2 := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  rw [coefficientAmbientWeights, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg M)]
  field_simp

theorem coefficientBlock_outside_variance_bound {M : ℕ} (hM : 0 < M)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (K : Matrix (Fin M) (Fin M) ℂ) :
    (∑ i, ∑ j, ‖coefficientBlockOutsideWeights v r e K i j‖ ^ 2 / M) ≤ ∑ i, ∑ j, ‖K i j‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  unfold coefficientBlockOutsideWeights
  split
  · simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using sq_nonneg ‖K i j‖
  · exact (coefficientAmbientWeights_variance hM K i j).le

end PeriodicBands
