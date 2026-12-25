module

public import NHBandPoisson.OpenPathFlatPrecision

/-! The first row, last row, and interior stencil of the open precision. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

private theorem openIncrementDifferenceMatrix_transpose_mulVec (n : ℕ)
    (u : Fin n → ℝ) (i : Fin (n + 1)) :
    ((openIncrementDifferenceMatrix n)ᵀ *ᵥ u) i =
      (∑ j : Fin n, if i = j.succ then u j else 0) -
        ∑ j : Fin n, if i = j.castSucc then u j else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, openIncrementDifferenceMatrix,
    Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]

private theorem sum_openIncrementDifference_succ (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, if i.succ = j.succ then u j else 0) = u i := by
  simp only [Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_openIncrementDifference_castSucc (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, if i.castSucc = j.castSucc then u j else 0) = u i := by
  simp only [Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem openPathFlatPrecision_mulVec_row (q : ℝ) (n : ℕ)
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (openPathFlatPrecision q n *ᵥ x) i =
      (2 * (1 - q) / 3) * x i +
        ((2 * q - 1) / 9) * (((openIncrementDifferenceMatrix n)ᵀ *ᵥ (openIncrementDifferenceMatrix n *ᵥ x)) i) +
        ((4 * q - 1) / 12) * ((if i = 0 then x 0 else 0) +
          (if i = Fin.last n then x (Fin.last n) else 0)) := by
  unfold openPathFlatPrecision quadraticOpenBulkPrecision
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, single_one_dotProduct, single_one_dotProduct]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Pi.single_apply, ite_mul, one_mul, zero_mul]

theorem openPathFlatPrecision_mulVec_first_twoFifths (n : ℕ) (x : Fin (n + 2) → ℝ) :
    (openPathFlatPrecision (2 / 5) (n + 1) *ᵥ x) 0 =
      (77 / 180) * x 0 + (1 / 45) * x ((0 : Fin (n + 1)).succ) := by
  let D := openIncrementDifferenceMatrix (n + 1)
  let y := D *ᵥ x
  have h := openIncrementDifferenceMatrix_transpose_mulVec (n + 1) y 0
  have hL : (∑ j : Fin (n + 1), if (0 : Fin (n + 2)) = j.succ then y j else 0) = 0 := by
    simp [Ne.symm (Fin.succ_ne_zero _)]
  have hR : (∑ j : Fin (n + 1), if (0 : Fin (n + 2)) = j.castSucc then y j else 0) = y 0 := by
    have he : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := Fin.ext rfl
    rw [he]
    exact sum_openIncrementDifference_castSucc (n + 1) y 0
  rw [hL, hR, zero_sub] at h
  rw [openPathFlatPrecision_mulVec_row, h]
  have hY : y 0 = x ((0 : Fin (n + 1)).succ) - x 0 := by
    unfold y D
    rw [openIncrementDifferenceMatrix_mulVec, Fin.castSucc_zero]
  rw [hY]
  have h0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro h'
    have hh := congrArg Fin.val h'
    simp at hh
  simp only [ite_true, ite_eq_right h0, add_zero]
  ring

theorem openPathFlatPrecision_mulVec_last_twoFifths (n : ℕ) (x : Fin (n + 2) → ℝ) :
    (openPathFlatPrecision (2 / 5) (n + 1) *ᵥ x) (Fin.last (n + 1)) =
      (77 / 180) * x (Fin.last (n + 1)) + (1 / 45) * x (Fin.last n).castSucc := by
  let D := openIncrementDifferenceMatrix (n + 1)
  let y := D *ᵥ x
  have h := openIncrementDifferenceMatrix_transpose_mulVec (n + 1) y (Fin.last (n + 1))
  have hL : (∑ j : Fin (n + 1), if Fin.last (n + 1) = j.succ then y j else 0) = y (Fin.last n) := by
    simpa only [Fin.succ_last] using sum_openIncrementDifference_succ (n + 1) y (Fin.last n)
  have hR : (∑ j : Fin (n + 1), if Fin.last (n + 1) = j.castSucc then y j else 0) = 0 := by
    simp [Ne.symm (Fin.castSucc_ne_last _)]
  rw [hL, hR, sub_zero] at h
  rw [openPathFlatPrecision_mulVec_row, h]
  have hY : y (Fin.last n) = x (Fin.last (n + 1)) - x (Fin.last n).castSucc := by
    unfold y D
    rw [openIncrementDifferenceMatrix_mulVec, Fin.succ_last]
  rw [hY]
  have h0 : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 := by
    intro h'
    have hh := congrArg Fin.val h'
    simp at hh
  simp only [ite_true, ite_eq_right h0, zero_add]
  ring

theorem openPathFlatPrecision_mulVec_inner_twoFifths (n : ℕ) (x : Fin (n + 2) → ℝ) (i : Fin n) :
    (openPathFlatPrecision (2 / 5) (n + 1) *ᵥ x) i.castSucc.succ =
      (16 / 45) * x i.castSucc.succ + (1 / 45) * (x i.castSucc.castSucc + x i.succ.succ) := by
  let D := openIncrementDifferenceMatrix (n + 1)
  let y := D *ᵥ x
  have h := openIncrementDifferenceMatrix_transpose_mulVec (n + 1) y i.castSucc.succ
  have he : i.castSucc.succ = i.succ.castSucc := Fin.succ_castSucc i
  have hL := sum_openIncrementDifference_succ (n + 1) y i.castSucc
  have hR := sum_openIncrementDifference_castSucc (n + 1) y i.succ
  rw [← he] at hR
  rw [hL, hR] at h
  rw [openPathFlatPrecision_mulVec_row, h]
  have hY (j : Fin (n + 1)) : y j = x j.succ - x j.castSucc := openIncrementDifferenceMatrix_mulVec _ x j
  have hlast : i.castSucc.succ ≠ Fin.last (n + 1) := by
    rw [he]
    exact Fin.castSucc_ne_last _
  simp only [ite_eq_right (Fin.succ_ne_zero i.castSucc), ite_eq_right hlast, add_zero, hY, ← he]
  ring

end NHBandPoisson
