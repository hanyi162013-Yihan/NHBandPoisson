module

public import NHBandPoisson.RevisedOpenPoly

/-! One step of the simple path expansion (C.9). The induction removes the
first vertex of a path. No invertibility is required. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson.ColumnPoly

variable {R : Type*} [CommRing R] {n : ℕ}

theorem adj_diag (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) :
    A.adjugate i i = (A.submatrix i.succAbove i.succAbove).det := by
  rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem adj_step (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) (j : Fin n) :
    A.adjugate i (i.succAbove j) =
      ∑ k, (-A i (i.succAbove k)) *
        (A.submatrix i.succAbove i.succAbove).adjugate k j := by
  let l := i.succAbove j
  have hil : i ≠ l := Fin.ne_succAbove _ _
  let B := A.updateRow l (A i)
  have hswap :
      (A.updateRow l (Pi.single i 1)).submatrix (Equiv.swap i l) id =
      B.updateRow i (Pi.single i 1) := by
    ext a b
    by_cases h : a = i
    · subst a
      simp
    by_cases h' : a = l
    · subst a
      simp [B, hil, hil.symm]
    simp [B, Equiv.swap_apply_of_ne_of_ne h h', h, h']
  let T := A.submatrix i.succAbove i.succAbove
  let v := fun k ↦ A i (i.succAbove k)
  have ht : B.submatrix i.succAbove i.succAbove = T.updateRow j v := by
    ext a b
    simp [B, T, l, v, Matrix.updateRow_apply]
  have h := congrArg Matrix.det hswap
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hil, ← Matrix.adjugate_apply A i l,
    ← Matrix.adjugate_apply B i i, adj_diag, ht,
    ← Matrix.cramer_transpose_apply T v j, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose, Matrix.mulVec, dotProduct] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
    Matrix.transpose_apply] at h
  simp only [neg_mul, Finset.sum_neg_distrib]
  simpa only [T, v, l, mul_comm] using (neg_eq_iff_eq_neg.mp h)

theorem adj_rowsum {E : Type*} [Fintype E] [DecidableEq E] (A : Matrix E E R)
    (v : E → R) (i : E) :
    ∑ j, A.adjugate i j * (∑ k, A j k * v k) = A.det * v i := by
  change (A.adjugate *ᵥ (A *ᵥ v)) i = _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

end NHBandPoisson.ColumnPoly
