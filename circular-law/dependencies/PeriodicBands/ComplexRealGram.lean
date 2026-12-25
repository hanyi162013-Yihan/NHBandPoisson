module

public import PeriodicBands.RealMatrixContraction
public import Mathlib.Analysis.Complex.Basic

/-! # The actual real Gram matrix of a complex matrix on real inputs -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def complexRealPartMatrix {κ ι : Type*} (T : Matrix κ ι ℂ) : Matrix κ ι ℝ := fun i j => (T i j).re

def complexImagPartMatrix {κ ι : Type*} (T : Matrix κ ι ℂ) : Matrix κ ι ℝ := fun i j => (T i j).im

def complexRealGram {κ ι : Type*} [Fintype κ] (T : Matrix κ ι ℂ) : Matrix ι ι ℝ :=
  (complexRealPartMatrix T).transpose * complexRealPartMatrix T +
    (complexImagPartMatrix T).transpose * complexImagPartMatrix T

theorem complexRealGram_posSemidef {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) : (complexRealGram T).PosSemidef := by
  apply Matrix.PosSemidef.add
  · simpa using Matrix.posSemidef_conjTranspose_mul_self (complexRealPartMatrix T)
  · simpa using Matrix.posSemidef_conjTranspose_mul_self (complexImagPartMatrix T)

theorem complex_real_input_mulVec_parts {κ ι : Type*} [Fintype ι]
    (T : Matrix κ ι ℂ) (x : ι → ℝ) (i : κ) :
    (T *ᵥ (fun j => (x j : ℂ))) i =
      ((complexRealPartMatrix T *ᵥ x) i : ℂ) + Complex.I * ((complexImagPartMatrix T *ᵥ x) i : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, complexRealPartMatrix, complexImagPartMatrix,
      Complex.mul_re, Complex.mul_im]

theorem real_rectangular_gram_energy {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Matrix κ ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((A.transpose * A) *ᵥ x) = ∑ i, (A *ᵥ x) i ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

theorem complexRealGram_energy {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (x : ι → ℝ) :
    x ⬝ᵥ (complexRealGram T *ᵥ x) = ∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i‖ ^ 2 := by
  rw [complexRealGram, Matrix.add_mulVec, dotProduct_add,
    real_rectangular_gram_energy, real_rectangular_gram_energy, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [complex_real_input_mulVec_parts]
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

theorem complexRealGram_trace {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) : (complexRealGram T).trace = ∑ i, ∑ j, ‖T i j‖ ^ 2 := by
  simp only [complexRealGram, Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, complexRealPartMatrix, complexImagPartMatrix]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

end PeriodicBands
