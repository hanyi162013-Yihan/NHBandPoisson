module

public import NHBandPoisson.KernelProjectionCofactors

/-! Homogeneous cofactor identities for a fixed-parameter kernel chart. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

/-- The signed maximal minors of a codimension-one matrix. -/
noncomputable def kernelSignedCofactor {n : ℕ} (C : Matrix (Fin n) (Fin (n+1)) ℂ)
    (j : Fin (n+1)) : ℂ :=
  (-1 : ℂ)^j.val * (C.submatrix id j.succAbove).det

private theorem fin_pad_row_submatrix {n : ℕ} (C : Matrix (Fin n) (Fin (n+1)) ℂ)
    (r : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    (Matrix.of (fun k l ↦ Fin.cases (r l) (fun b ↦ C b l) k)).submatrix
      (0 : Fin (n+1)).succAbove j.succAbove = C.submatrix id j.succAbove := by
  ext a b
  simp

/-- Every tangent-column cofactor is proportional to its kernel coordinate.
The identity holds even for a rank-deficient matrix. -/
theorem kernelSignedCofactor_mul_coord {n : ℕ} (C : Matrix (Fin n) (Fin (n+1)) ℂ)
    (v : Fin (n+1) → ℂ) (hv : C *ᵥ v = 0) (i j : Fin (n+1)) :
    kernelSignedCofactor C i * v j = v i * kernelSignedCofactor C j := by
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    Matrix.of (fun k l ↦ Fin.cases (if l=i then 1 else 0) (fun b ↦ C b l) k)
  have hB : B *ᵥ v = Pi.single 0 (v i) := by
    funext k
    refine Fin.cases ?_ (fun b ↦ ?_) k
    · simp [B, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq']
    · change (∑ l, C b l * v l) = (Pi.single (0 : Fin (n+1)) (v i) : Fin (n+1) → ℂ) b.succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero b)]
      exact congrFun hv b
  have hAdj (k : Fin (n+1)) : B.adjugate k 0 = kernelSignedCofactor C k := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, zero_add, kernelSignedCofactor]
    rw [show B.submatrix (0 : Fin (n+1)).succAbove k.succAbove = C.submatrix id k.succAbove
      from fin_pad_row_submatrix C (fun l ↦ if l=i then 1 else 0) k]
  have hDet : B.det = kernelSignedCofactor C i := by
    rw [Matrix.det_succ_row B 0]
    have h (k : Fin (n+1)) :
        (-1 : ℂ)^(0 + k.val) * B 0 k * (B.submatrix (0 : Fin (n+1)).succAbove k.succAbove).det =
          if k=i then kernelSignedCofactor C i else 0 := by
      by_cases hk : k=i
      · subst k
        rw [show B.submatrix (0 : Fin (n+1)).succAbove i.succAbove = C.submatrix id i.succAbove
          from fin_pad_row_submatrix C (fun l ↦ if l=i then 1 else 0) i]
        simp [B, kernelSignedCofactor]
      · simp [B, hk]
    simp_rw [Fin.val_zero, h]
    simp
  have h := congrFun (show B.adjugate *ᵥ (B *ᵥ v) = (B.det : ℂ) • v by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]) j
  rw [hB, Matrix.mulVec_single] at h
  change B.adjugate j 0 * v i = B.det * v j at h
  rw [hAdj, hDet, mul_comm (kernelSignedCofactor C j)] at h
  exact h.symm

/-- The covariance Gram determinant is the sum of all squared maximal
column minors. -/
theorem det_mul_conjTranspose_eq_sum_kernelCofactors {n : ℕ}
    (C : Matrix (Fin n) (Fin (n+1)) ℂ) :
    (C * Cᴴ).det = ((∑ j, ‖kernelSignedCofactor C j‖^2 : ℝ) : ℂ) := by
  rw [det_mul_eq_sum_deleted_column, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : Cᴴ.submatrix j.succAbove id = (C.submatrix id j.succAbove)ᴴ := by
    ext a b
    rfl
  rw [h, Matrix.det_conjTranspose, kernelSignedCofactor, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Complex.ofReal_pow]
  exact Complex.mul_conj' _

/-- When a projective chart pins one nonzero coordinate, the Jacobian
minor can be expressed using the coordinate-free Gram determinant. -/
theorem kernelCofactor_norm_sq_mul_total_eq {n : ℕ}
    (C : Matrix (Fin n) (Fin (n+1)) ℂ) (v : Fin (n+1) → ℂ)
    (hv : C *ᵥ v = 0) (i : Fin (n+1)) :
    ‖kernelSignedCofactor C i‖^2 * (∑ j, ‖v j‖^2) =
      ‖v i‖^2 * ∑ j, ‖kernelSignedCofactor C j‖^2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun t : ℂ ↦ ‖t‖^2) (kernelSignedCofactor_mul_coord C v hv i j)
  simpa only [norm_mul, mul_pow] using h

end NHBandPoisson
