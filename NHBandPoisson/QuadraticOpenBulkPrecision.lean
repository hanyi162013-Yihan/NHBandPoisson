module

public import NHBandPoisson.QuadraticRingPrefixCovariance

/-! Quadratic bulk energy on an open chain of increments, with the
wraparound difference omitted. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

def openIncrementDifferenceMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0)

theorem openIncrementDifferenceMatrix_mulVec (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    (openIncrementDifferenceMatrix n *ᵥ x) i = x i.succ - x i.castSucc := by
  simp only [openIncrementDifferenceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem sum_sq_openIncrementDifferenceMatrix_le (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (∑ i, ((openIncrementDifferenceMatrix n *ᵥ x) i) ^ 2) ≤ 4 * ∑ i, x i ^ 2 := by
  have hl : (∑ i : Fin n, x i.castSucc ^ 2) ≤ ∑ i, x i ^ 2 := by
    rw [Fin.sum_univ_castSucc (fun i ↦ x i ^ 2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hr : (∑ i : Fin n, x i.succ ^ 2) ≤ ∑ i, x i ^ 2 := by
    rw [Fin.sum_univ_succ (fun i ↦ x i ^ 2)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin n, (2 * (x i.succ ^ 2 + x i.castSucc ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [openIncrementDifferenceMatrix_mulVec]
      nlinarith only [sq_nonneg (x i.succ + x i.castSucc)]
    _ = 2 * ((∑ i : Fin n, x i.succ ^ 2) + ∑ i : Fin n, x i.castSucc ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by linarith only [hl, hr]

/-- The open bulk precision has the same local coefficients as the ring
Hessian and uses only the differences between successive increments. -/
def quadraticOpenBulkPrecision (q : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (2 * (1 - q) / 3) • 1 +
    ((2 * q - 1) / 9) • ((openIncrementDifferenceMatrix n)ᵀ * openIncrementDifferenceMatrix n)

theorem quadraticOpenBulkPrecision_dotProduct (q : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (quadraticOpenBulkPrecision q n *ᵥ x) =
      (2 * (1 - q) / 3) * (∑ i, x i ^ 2) +
        ((2 * q - 1) / 9) * ∑ i, ((openIncrementDifferenceMatrix n *ᵥ x) i) ^ 2 := by
  rw [quadraticOpenBulkPrecision, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [smul_eq_mul, dotProduct, pow_two]

theorem quadraticOpenBulkPrecision_coercive (q : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    min (2 * (1 - q) / 3) (2 * (1 + q) / 9) * (∑ i, x i ^ 2) ≤
      x ⬝ᵥ (quadraticOpenBulkPrecision q n *ᵥ x) := by
  let a := 2 * (1 - q) / 3
  let b := (2 * q - 1) / 9
  let X := ∑ i, x i ^ 2
  let Y := ∑ i, ((openIncrementDifferenceMatrix n *ᵥ x) i) ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY₁ : Y ≤ 4 * X := sum_sq_openIncrementDifferenceMatrix_le n x
  rw [quadraticOpenBulkPrecision_dotProduct]
  change min a (2 * (1 + q) / 9) * X ≤ a * X + b * Y
  by_cases hb : 0 ≤ b
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hX).trans
      (le_add_of_nonneg_right (mul_nonneg hb hY))
  · have h := mul_le_mul_of_nonpos_left hY₁ (le_of_not_ge hb)
    have he : 2 * (1 + q) / 9 = a + 4 * b := by unfold a b; ring
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hX).trans (by rw [he]; linarith only [h])

theorem posDef_quadraticOpenBulkPrecision {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    (quadraticOpenBulkPrecision q n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · apply Matrix.isHermitian_iff_isSymm.mpr
    change (quadraticOpenBulkPrecision q n)ᵀ = quadraticOpenBulkPrecision q n
    simp only [quadraticOpenBulkPrecision, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro x hx
    have ha : 0 < min (2 * (1 - q) / 3) (2 * (1 + q) / 9) :=
      lt_min (by linarith only [hq']) (by linarith only [hq])
    have hX : 0 < ∑ i, x i ^ 2 := by
      by_contra! h
      apply hx
      funext i
      have hi := Finset.single_le_sum (f := fun j ↦ x j ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      change x i = 0
      nlinarith only [hi.trans h]
    exact (mul_pos ha hX).trans_le (quadraticOpenBulkPrecision_coercive q n x)

theorem quadraticOpenBulkPrecision_mulVec_const (q : ℝ) (n : ℕ) (c : ℝ) :
    quadraticOpenBulkPrecision q n *ᵥ (fun _ ↦ c) = fun _ ↦ (2 * (1 - q) / 3) * c := by
  have h : openIncrementDifferenceMatrix n *ᵥ (fun _ ↦ c) = 0 := by
    funext i
    rw [openIncrementDifferenceMatrix_mulVec]
    exact sub_self _
  rw [quadraticOpenBulkPrecision, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, smul_zero, add_zero]
  rfl

end NHBandPoisson
