module

public import NHBandPoisson.JointPhasePotentialCoercivity
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! The diagonal angle matrix decomposes into a left-constrained
component and explicit normal components in the active columns. -/

@[expose] public section

open scoped Matrix ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathProfileWindow (u : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ OpenAdjacent i j), u i

theorem pathProfileWindow_pos {u : Fin n → ℝ} (hu : ∀ i, 0<u i) (j : Fin n) :
    0<pathProfileWindow u j := by
  unfold pathProfileWindow
  exact (hu j).trans_le (Finset.single_le_sum (fun i _ ↦ (hu i).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩))

noncomputable def pathAngleNormalCoefficient (u : Fin n → ℝ) (w : Fin n → ℂ) (j : Fin n) : ℂ :=
  ((Real.sqrt (u j):ℂ)*w j)/(pathProfileWindow u j:ℂ)

noncomputable def pathAngleNormalMatrix (u : Fin n → ℝ) (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if OpenAdjacent i j then (Real.sqrt (u i):ℂ)*pathAngleNormalCoefficient u w j else 0

noncomputable def pathAngleProjectedMatrix (u : Fin n → ℝ) (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal w-pathAngleNormalMatrix u w

theorem pathAngleNormalMatrix_supported (u : Fin n → ℝ) (w : Fin n → ℂ) (i j : Fin n)
    (h : ¬OpenAdjacent i j) : pathAngleNormalMatrix u w i j=0 := by
  simp [pathAngleNormalMatrix,h]

theorem pathAngleProjectedMatrix_supported (u : Fin n → ℝ) (w : Fin n → ℂ) (i j : Fin n)
    (h : ¬OpenAdjacent i j) : pathAngleProjectedMatrix u w i j=0 := by
  have hij : i≠j := fun he ↦ h (Or.inl he)
  simp [pathAngleProjectedMatrix,pathAngleNormalMatrix,h,Matrix.diagonal_apply_ne _ hij]

theorem vecMul_pathAngleNormalMatrix (u : Fin n → ℝ) (hu : ∀ i, 0<u i) (w : Fin n → ℂ) :
    (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*pathAngleNormalMatrix u w=
      fun j ↦ (Real.sqrt (u j):ℂ)*w j := by
  funext j
  unfold Matrix.vecMul dotProduct
  have h (i : Fin n) : (Real.sqrt (u i):ℂ)*pathAngleNormalMatrix u w i j =
      if OpenAdjacent i j then (u i:ℂ)*pathAngleNormalCoefficient u w j else 0 := by
    by_cases hi : OpenAdjacent i j
    · simp only [pathAngleNormalMatrix,Matrix.of_apply,ite_eq_left hi,← mul_assoc]
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hu i).le]
    · simp [pathAngleNormalMatrix,hi]
  simp only [h,← Finset.sum_filter,← Finset.sum_mul,← Complex.ofReal_sum]
  change (pathProfileWindow u j:ℂ)*pathAngleNormalCoefficient u w j=_
  unfold pathAngleNormalCoefficient
  field_simp [Complex.ofReal_ne_zero.mpr (pathProfileWindow_pos hu j).ne']

theorem vecMul_pathAngleProjectedMatrix (u : Fin n → ℝ) (hu : ∀ i, 0<u i) (w : Fin n → ℂ) :
    (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*pathAngleProjectedMatrix u w=0 := by
  unfold pathAngleProjectedMatrix
  rw [Matrix.vecMul_sub,vecMul_pathAngleNormalMatrix u hu]
  funext j
  change (((fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*Matrix.diagonal w) j)-
    (Real.sqrt (u j):ℂ)*w j=0
  rw [Matrix.vecMul_diagonal]
  exact sub_self _

theorem sq_norm_pathAngleNormalMatrix (u : Fin n → ℝ) (hu : ∀ i, 0<u i) (w : Fin n → ℂ) :
    ‖pathAngleNormalMatrix u w‖^2 = ∑ j, (u j/pathProfileWindow u j)*‖w j‖^2 := by
  rw [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass]
  apply Finset.sum_congr rfl
  intro j _
  have h (i : Fin n) :
      ‖pathAngleNormalMatrix u w i j‖^2 =
        if OpenAdjacent i j then u i*‖pathAngleNormalCoefficient u w j‖^2 else 0 := by
    by_cases hi : OpenAdjacent i j
    · simp only [pathAngleNormalMatrix,Matrix.of_apply,ite_eq_left hi,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hu i).le]
    · simp [pathAngleNormalMatrix,hi]
  simp only [h,← Finset.sum_filter,← Finset.sum_mul]
  change pathProfileWindow u j*‖pathAngleNormalCoefficient u w j‖^2=_
  unfold pathAngleNormalCoefficient
  rw [norm_div,norm_mul,div_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hu j).le,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pathProfileWindow_pos hu j)]
  field_simp [(pathProfileWindow_pos hu j).ne']

end NHBandPoisson
