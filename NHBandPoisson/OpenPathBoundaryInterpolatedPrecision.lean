module

public import NHBandPoisson.OpenPathFlatPrecision

/-! Turning on either exact endpoint correction preserves a common
positive precision bound along the interpolation. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

/-- The open bulk precision with independently interpolated endpoint corrections. -/
def openPathBoundaryInterpolatedPrecision (q : ℝ) (n : ℕ) (s t : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let e : Fin (n + 1) → ℝ := Pi.single 0 1
  let f : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  quadraticOpenBulkPrecision q n +
    ((4 * q - 1) / 12) • (s • Matrix.vecMulVec e e + t • Matrix.vecMulVec f f)

@[simp]
theorem openPathBoundaryInterpolatedPrecision_zero (q : ℝ) (n : ℕ) :
    openPathBoundaryInterpolatedPrecision q n 0 0 = quadraticOpenBulkPrecision q n := by
  simp [openPathBoundaryInterpolatedPrecision]

@[simp]
theorem openPathBoundaryInterpolatedPrecision_one (q : ℝ) (n : ℕ) :
    openPathBoundaryInterpolatedPrecision q n 1 1 = openPathFlatPrecision q n := by
  simp [openPathBoundaryInterpolatedPrecision, openPathFlatPrecision]

theorem openPathBoundaryInterpolatedPrecision_dotProduct (q : ℝ) (n : ℕ) (s t : ℝ)
    (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (openPathBoundaryInterpolatedPrecision q n s t *ᵥ x) =
      x ⬝ᵥ (quadraticOpenBulkPrecision q n *ᵥ x) +
        ((4 * q - 1) / 12) * (s * (x 0) ^ 2 + t * (x (Fin.last n)) ^ 2) := by
  have h (i : Fin (n + 1)) :
      x ⬝ᵥ (Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1) *ᵥ x) = (x i) ^ 2 := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x (Pi.single i 1), single_one_dotProduct]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, pow_two]
  unfold openPathBoundaryInterpolatedPrecision
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, h, h]
  rfl

theorem openPathBoundaryInterpolatedPrecision_coercive {q s t : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (2 * (1 - q) / 9) * (∑ i, x i ^ 2) ≤
      x ⬝ᵥ (openPathBoundaryInterpolatedPrecision q n s t *ᵥ x) := by
  let a := 2 * (1 - q) / 9
  let b := (4 * q - 1) / 12
  have ha : a ≤ min (2 * (1 - q) / 3) (2 * (1 + q) / 9) := by
    unfold a
    exact le_min (by linarith only [hq']) (by linarith only [hq])
  have hB := (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))).trans
    (quadraticOpenBulkPrecision_coercive q n x)
  have hR := openPathFlatPrecision_quadratic_ge hq hq' n x
  rw [openPathFlatPrecision_dotProduct] at hR
  rw [openPathBoundaryInterpolatedPrecision_dotProduct]
  by_cases hb : 0 ≤ b
  · exact hB.trans (le_add_of_nonneg_right (mul_nonneg hb
      (add_nonneg (mul_nonneg hs₀ (sq_nonneg _)) (mul_nonneg ht₀ (sq_nonneg _)))))
  · refine hR.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left ?_ (le_of_not_ge hb)))
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) hs₁) (mul_le_of_le_one_left (sq_nonneg _) ht₁)

theorem openPathBoundaryInterpolatedPrecision_quadratic_le {q s t : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (openPathBoundaryInterpolatedPrecision q n s t *ᵥ x) ≤ 3 * ∑ i, x i ^ 2 := by
  let X := ∑ i, x i ^ 2
  let Y := ∑ i, ((openIncrementDifferenceMatrix n *ᵥ x) i) ^ 2
  let E := s * (x 0) ^ 2 + t * (x (Fin.last n)) ^ 2
  let b := (4 * q - 1) / 12
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY' : Y ≤ 4 * X := sum_sq_openIncrementDifferenceMatrix_le n x
  have hE : 0 ≤ E := add_nonneg (mul_nonneg hs₀ (sq_nonneg _)) (mul_nonneg ht₀ (sq_nonneg _))
  have hSingle (i : Fin (n + 1)) : x i ^ 2 ≤ X :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  have hE' : E ≤ 2 * X := by
    have hL := (mul_le_of_le_one_left (sq_nonneg (x 0)) hs₁).trans (hSingle 0)
    have hR := (mul_le_of_le_one_left (sq_nonneg (x (Fin.last n))) ht₁).trans (hSingle (Fin.last n))
    unfold E
    linarith only [hL, hR]
  have ha := mul_le_mul_of_nonneg_right (show 2 * (1 - q) / 3 ≤ 2 / 3 by linarith only [hq]) hX
  have hbb := mul_le_mul_of_nonneg_right (show (2 * q - 1) / 9 ≤ 1 / 9 by linarith only [hq']) hY
  have hd := mul_le_mul_of_nonneg_right (show b ≤ 1 / 4 by unfold b; linarith only [hq']) hE
  rw [openPathBoundaryInterpolatedPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct]
  change 2 * (1 - q) / 3 * X + (2 * q - 1) / 9 * Y + b * E ≤ 3 * X
  linarith only [ha, hbb, hd, hY', hE', hX]

theorem posDef_openPathBoundaryInterpolatedPrecision {q s t : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (n : ℕ) :
    (openPathBoundaryInterpolatedPrecision q n s t).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    let H := quadraticOpenBulkPrecision q n
    let e : Fin (n + 1) → ℝ := Pi.single 0 1
    let f : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
    have hh : H.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (posDef_quadraticOpenBulkPrecision hq hq' n).isHermitian
    have h (v : Fin (n + 1) → ℝ) : (Matrix.vecMulVec v v).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
    exact hh.add ((((h e).smul s).add ((h f).smul t)).smul _)
  · intro x hx
    have hX : 0 < ∑ i, x i ^ 2 := by
      by_contra! h
      apply hx
      funext i
      have hi := Finset.single_le_sum (f := fun j ↦ x j ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      change x i = 0
      nlinarith only [hi.trans h]
    exact (mul_pos (by positivity [sub_pos.mpr hq']) hX).trans_le
      (openPathBoundaryInterpolatedPrecision_coercive hq hq'.le hs₀ hs₁ ht₀ ht₁ n x)

end NHBandPoisson
