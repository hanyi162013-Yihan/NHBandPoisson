module

public import PeriodicBands.VariableBlockAssembly
public import PeriodicBands.ArbitraryBlockArrayC10
public import PeriodicBands.OriginalRegularizedMoments

/-! # Exact C.10 decomposition of an actual variance profile and original law pattern -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def profileAmbientWeights {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => Real.sqrt (M : ℝ) * Real.sqrt (S i j)

def profileBlockOutsideWeights {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (S : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => if variableBlockNumber v r (e.symm i) = variableBlockNumber v r (e.symm j)
    then 0 else profileAmbientWeights S i j

def profileBlockDiagonalWeights {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (S : Matrix (Fin M) (Fin M) ℝ) :
    (k : ℕ) → Fin (v k) → Fin (v k) → ℝ :=
  variableDiagonalData v r ((profileAmbientWeights S).submatrix e e) 0

def profileBlockTags {F : Type*} {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (τ : Fin M → Fin M → F) (f₀ : F) :
    (k : ℕ) → Fin (v k) → Fin (v k) → F :=
  variableDiagonalData v r ((Matrix.of τ).submatrix e e) f₀

theorem profileBlockOutsideWeights_zero {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (S : Matrix (Fin M) (Fin M) ℝ) :
    VariableDiagonalWeightsZero v (profileBlockOutsideWeights v r e S) r e.toEmbedding := by
  apply variable_diagonal_weights_zero_of_blocks
  intro k hk i j
  simp only [profileBlockOutsideWeights, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
    variableBlockNumber_inclusion v r k hk, if_true]

theorem profileBlock_weights_assembled {M : ℕ} (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (S : Matrix (Fin M) (Fin M) ℝ) :
    variableFlatWeights v (profileBlockDiagonalWeights v r e S) (profileBlockOutsideWeights v r e S)
      r e.toEmbedding = (profileAmbientWeights S).submatrix e e := by
  apply variable_flat_weights_eq_of_blocks
  · intro k hk i j
    exact variableDiagonalData_apply v r k hk _ 0 i j
  · intro i j hij
    simp only [profileBlockOutsideWeights, Equiv.coe_toEmbedding, Equiv.symm_apply_apply, if_neg hij]

theorem profileBlock_original_matrix {M : ℕ} (hM : 0 < M) (v : ℕ → ℕ) (r : ℕ)
    (e : VariableBlockIndex v r ≃ Fin M) (S : Matrix (Fin M) (Fin M) ℝ)
    (D : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → Fin M → ℝ) :
    finiteOriginalMatrix v (profileBlockDiagonalWeights v r e S) (profileBlockOutsideWeights v r e S) D r e x =
      varianceProfileMatrix S D (Function.uncurry x) := by
  have hRoot : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hM))
  unfold finiteOriginalMatrix
  rw [profileBlock_weights_assembled]
  ext i j
  simp only [Matrix.add_apply, ambientWeightedMatrix, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    profileAmbientWeights, varianceProfileMatrix, Function.uncurry_apply_pair]
  congr 2
  field_simp <;> ring

theorem profileBlock_original_entry_law {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (τ : Fin M → Fin M → F) (f₀ : F) (i j : Fin M) :
    finiteOriginalEntryLaw laws (fun a b => laws (τ a b)) v (profileBlockTags v r e τ f₀) r e i j =
      laws (τ i j) := by
  unfold finiteOriginalEntryLaw
  have hDiag : ∀ k : ℕ, ∀ hk : k < r, ∀ i j : Fin (v k), profileBlockTags v r e τ f₀ k i j =
      τ (e (variableBlockInclusion v r k hk i)) (e (variableBlockInclusion v r k hk j)) := by
    intro k hk i j
    exact variableDiagonalData_apply v r k hk _ f₀ i j
  rw [variable_flat_entry_law_eq_of_blocks laws v r e.toEmbedding τ _ hDiag]
  simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]

theorem profileBlock_original_array_law {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (τ : Fin M → Fin M → F) (f₀ : F) :
    finiteOriginalArrayLaw laws (fun a b => laws (τ a b)) v (profileBlockTags v r e τ f₀) r e =
      Measure.pi (fun i => Measure.pi (fun j => (laws (τ i j)).law)) := by
  unfold finiteOriginalArrayLaw
  simp only [profileBlock_original_entry_law]

theorem profileBlock_curry_measurePreserving {F : Type*} (laws : F → RealEntryLaw) {M : ℕ}
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (τ : Fin M → Fin M → F) (f₀ : F) :
    MeasurePreserving (Function.curry : (Fin M × Fin M → ℝ) → (Fin M → Fin M → ℝ))
      (originalFlatEntryMeasure (fun p => laws (τ p.1 p.2)))
      (finiteOriginalArrayLaw laws (fun a b => laws (τ a b)) v (profileBlockTags v r e τ f₀) r e) := by
  rw [profileBlock_original_array_law]
  have hUnc : MeasurePreserving (MeasurableEquiv.curry (Fin M) (Fin M) ℝ).symm
      (Measure.pi (fun i => Measure.pi (fun j => (laws (τ i j)).law)))
      (originalFlatEntryMeasure (fun p => laws (τ p.1 p.2))) := by
    simpa only [MeasurableEquiv.coe_curry_symm] using!
      independent_rows_uncurry_measurePreserving (fun p : Fin M × Fin M => (laws (τ p.1 p.2)).law)
  exact hUnc.symm

theorem profileAmbientWeights_variance {M : ℕ} (hM : 0 < M)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j) (i j : Fin M) :
    profileAmbientWeights S i j ^ 2 / M = S i j := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  rw [profileAmbientWeights, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (hS i j)]
  field_simp

theorem profileBlock_outside_variance_bound {M : ℕ} (hM : 0 < M)
    (v : ℕ → ℕ) (r : ℕ) (e : VariableBlockIndex v r ≃ Fin M)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j) :
    (∑ i, ∑ j, profileBlockOutsideWeights v r e S i j ^ 2 / M) ≤ ∑ i, ∑ j, S i j := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  unfold profileBlockOutsideWeights
  split
  · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using hS i j
  · exact (profileAmbientWeights_variance hM S hS i j).le

end PeriodicBands
