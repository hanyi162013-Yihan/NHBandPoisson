module

public import NHBandPoisson.OpenPathFlatEnergyHessian

/-! The exact flat-profile open Hessian is a positive definite
rank-two perturbation of the coupled bulk precision. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

/-- Each boundary contributes the difference between the endpoint curvature
and one interior incidence. -/
def openPathFlatPrecision (q : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let e : Fin (n + 1) → ℝ := Pi.single 0 1
  let f : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  quadraticOpenBulkPrecision q n +
    ((4 * q - 1) / 12) • (Matrix.vecMulVec e e + Matrix.vecMulVec f f)

theorem openPathFlatPrecision_dotProduct (q : ℝ) (n : ℕ) (h : Fin (n + 1) → ℝ) :
    h ⬝ᵥ (openPathFlatPrecision q n *ᵥ h) =
      h ⬝ᵥ (quadraticOpenBulkPrecision q n *ᵥ h) + ((4 * q - 1) / 12) * ((h 0) ^ 2 + (h (Fin.last n)) ^ 2) := by
  have hE (i : Fin (n + 1)) :
      h ⬝ᵥ (Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1) *ᵥ h) = (h i) ^ 2 := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm h (Pi.single i 1),
      single_one_dotProduct]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, pow_two]
  unfold openPathFlatPrecision
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.add_mulVec, dotProduct_add, hE, hE]
  rfl

theorem hasDerivAt_deriv_openPathFlatLineEnergy_precision (q r : ℝ) {n : ℕ} (h : Fin (n + 1) → ℝ) :
    HasDerivAt (deriv (openPathFlatLineEnergy q r h)) (h ⬝ᵥ (openPathFlatPrecision q n *ᵥ h)) 0 := by
  rw [openPathFlatPrecision_dotProduct]
  exact hasDerivAt_deriv_openPathFlatLineEnergy q r h

theorem openPathFlatPrecision_quadratic_ge {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (2 * (1 - q) / 9) * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x) := by
  let a := (1 - q) / 9
  let b := (2 * q - 1) / 9
  let X := ∑ i, x i ^ 2
  let B := (x 0) ^ 2 + (x (Fin.last n)) ^ 2
  let J (j : Fin n) := (x j.castSucc) ^ 2 + (x j.succ) ^ 2
  let Y (j : Fin n) := (x j.succ - x j.castSucc) ^ 2
  have hJ : (∑ j, J j) = 2 * X - B := by
    have hL := Fin.sum_univ_castSucc (fun i ↦ x i ^ 2)
    have hR := Fin.sum_univ_succ (fun i ↦ x i ^ 2)
    unfold J X B
    rw [Finset.sum_add_distrib]
    linarith only [hL, hR]
  have hpoint (j : Fin n) : a * J j ≤ 3 * a * J j + b * Y j := by
    have hf : 3 * a * J j + b * Y j =
        a * J j + a * (x j.castSucc + x j.succ) ^ 2 + q / 9 * Y j := by
      unfold a b J Y
      ring
    rw [hf]
    have ha : 0 ≤ a := by unfold a; positivity [sub_nonneg.mpr hq']
    have hb : 0 ≤ q / 9 := by positivity
    exact (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))).trans
      (le_add_of_nonneg_right (mul_nonneg hb (sq_nonneg _)))
  have hsum : a * (∑ j, J j) ≤ 3 * a * (∑ j, J j) + b * ∑ j, Y j := by
    calc
      _ = ∑ j, a * J j := Finset.mul_sum Finset.univ _ a
      _ ≤ ∑ j, (3 * a * J j + b * Y j) := Finset.sum_le_sum fun j _ ↦ hpoint j
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_add_distrib]
  rw [hJ] at hsum
  have hB : a * B ≤ B / 4 := by
    have ha : a ≤ 1 / 4 := by unfold a; linarith only [hq]
    have hB : 0 ≤ B := by unfold B; positivity
    linarith only [mul_le_mul_of_nonneg_right ha hB]
  rw [openPathFlatPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct]
  simp only [openIncrementDifferenceMatrix_mulVec]
  change (2 * (1 - q) / 9) * X ≤ (2 * (1 - q) / 3) * X + b * (∑ j, Y j) + ((4 * q - 1) / 12) * B
  unfold a at hsum hB
  linarith only [hsum, hB]

theorem posDef_openPathFlatPrecision {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    (openPathFlatPrecision q n).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    let H := quadraticOpenBulkPrecision q n
    let e : Fin (n + 1) → ℝ := Pi.single 0 1
    let f : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
    have hH : H.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (posDef_quadraticOpenBulkPrecision hq hq' n).isHermitian
    have hs (v : Fin (n + 1) → ℝ) : (Matrix.vecMulVec v v).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
    exact hH.add (((hs e).add (hs f)).smul _)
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
      (openPathFlatPrecision_quadratic_ge hq hq'.le n x)

end NHBandPoisson
