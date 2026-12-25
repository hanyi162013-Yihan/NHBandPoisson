module

public import NHBandPoisson.SpectralColumnMoment

/-! Pass Cauchy--Binet from deterministic matrices to row moments on the bonds. -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace NHBandPoisson

/-- Row moments after a common linear map on the right of the edge matrix. -/
noncomputable def transformEdgeMoments {n : ℕ}
    (M : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin n) ℂ) (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Bᵀ * M i * (Bᵀ)ᴴ

/-- Delete one edge coordinate from all row moments. -/
def deleteEdgeMoments {n : ℕ}
    (M : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (e : Fin (n + 1))
    (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  (M i).submatrix e.succAbove e.succAbove

theorem transformEdgeMoments_gram {n : ℕ}
    (A : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin n) ℂ) :
    transformEdgeMoments (fun i ↦ A i * (A i)ᴴ) B =
      fun i ↦ (Bᵀ * A i) * (Bᵀ * A i)ᴴ := by
  funext i
  unfold transformEdgeMoments
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem deleteEdgeMoments_gram {n : ℕ}
    (A : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (e : Fin (n + 1)) :
    deleteEdgeMoments (fun i ↦ A i * (A i)ᴴ) e =
      fun i ↦ (A i).submatrix e.succAbove id * ((A i).submatrix e.succAbove id)ᴴ := by
  funext i
  ext c d
  simp only [deleteEdgeMoments, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]

/-- The bond-minor upper bound in Appendix C.1 before inserting the incidence
matrix. The scalar coefficient of each omitted bond is its incidence minor. -/
theorem determinantMoment_transformEdges_le_sum {n : ℕ}
    (M : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hM : ∀ i, (M i).PosSemidef)
    (B : Matrix (Fin (n + 1)) (Fin n) ℂ) :
    (determinantMoment (transformEdgeMoments M B)).re ≤
      (n + 1 : ℝ) * ∑ e : Fin (n + 1),
        ‖(B.submatrix e.succAbove id).det‖ ^ 2 * (determinantMoment (deleteEdgeMoments M e)).re := by
  choose A hA using fun i ↦ exists_gram_of_posSemidef (M i) (hM i)
  rw [show M = (fun i ↦ A i * (A i)ᴴ) from funext hA, transformEdgeMoments_gram, determinantMoment_gram_re]
  let X (f : Fin n → Fin (n + 1)) : Matrix (Fin n) (Fin (n + 1)) ℂ :=
    Matrix.of fun i e ↦ A i e (f i)
  let a (f : Fin n → Fin (n + 1)) (e : Fin (n + 1)) : ℝ := ‖((X f).submatrix id e.succAbove).det‖ ^ 2
  let b (e : Fin (n + 1)) : ℝ := ‖(B.submatrix e.succAbove id).det‖ ^ 2
  have hX (f : Fin n → Fin (n + 1)) :
      Matrix.of (fun i j ↦ (Bᵀ * A i) j (f i)) = X f * B := by
    ext i j
    simp only [Matrix.of_apply, X, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hdel (e : Fin (n + 1)) :
      (determinantMoment (deleteEdgeMoments (fun i ↦ A i * (A i)ᴴ) e)).re =
        ∑ f : Fin n → Fin (n + 1), a f e := by
    rw [deleteEdgeMoments_gram, determinantMoment_gram_re]
    rfl
  simp_rw [hX, hdel]
  calc
    _ ≤ ∑ f : Fin n → Fin (n + 1), (n + 1 : ℝ) * ∑ e, a f e * b e :=
      Finset.sum_le_sum fun f _ ↦ norm_det_mul_sq_le_deleted_column_sum (X f) B
    _ = (n + 1 : ℝ) * ∑ e, b e * ∑ f : Fin n → Fin (n + 1), a f e := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
    _ = _ := rfl

end NHBandPoisson
