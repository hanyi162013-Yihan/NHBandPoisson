module

public import NHBandPoisson.QuadraticOpenBulkPrecision
public import NHBandPoisson.QuadraticRingEnergyRemainder

/-! Removing the wraparound difference is a rank-one update of the
quadratic precision. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

/-- The closing edge of the increment chain. -/
def openIncrementClosingDirection (n : ℕ) : Fin (n + 1) → ℝ :=
  Pi.single 0 1 - Pi.single (Fin.last n) 1

theorem openIncrementClosingDirection_dotProduct (n : ℕ) (x : Fin (n + 1) → ℝ) :
    openIncrementClosingDirection n ⬝ᵥ x = x 0 - x (Fin.last n) := by
  rw [openIncrementClosingDirection, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]

theorem sum_abs_openIncrementClosingDirection_le (n : ℕ) :
    (∑ i, |openIncrementClosingDirection n i|) ≤ 2 := by
  calc
    _ ≤ ∑ i : Fin (n + 1), (|Pi.single (0 : Fin (n + 1)) (1 : ℝ) i| +
          |Pi.single (Fin.last n) (1 : ℝ) i|) :=
      Finset.sum_le_sum fun i _ ↦ by
        let u := (Pi.single 0 1 : Fin (n + 1) → ℝ) i
        let v := (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) i
        change |u - v| ≤ |u| + |v|
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le u 0 v
    _ = _ := by
      simp only [Pi.single_apply, apply_ite abs, abs_one, abs_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num

private theorem ring_increment_difference_squares (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (∑ i, (x i - x ((finRotate (n + 1)).symm i)) ^ 2) =
      (openIncrementClosingDirection n ⬝ᵥ x) ^ 2 +
        ∑ j, ((openIncrementDifferenceMatrix n *ᵥ x) j) ^ 2 := by
  have h₀ : (finRotate (n + 1)).symm 0 = Fin.last n := by
    apply (finRotate (n + 1)).injective
    rw [Equiv.apply_symm_apply, finRotate_last]
  have hj (j : Fin n) : (finRotate (n + 1)).symm j.succ = j.castSucc := by
    apply (finRotate (n + 1)).injective
    rw [Equiv.apply_symm_apply]
    exact (finRotate_of_lt j.isLt).symm
  rw [Fin.sum_univ_succ (fun i ↦ (x i - x ((finRotate (n + 1)).symm i)) ^ 2), h₀,
    openIncrementClosingDirection_dotProduct]
  simp only [hj, openIncrementDifferenceMatrix_mulVec]

private theorem eq_of_isSymm_same_quadratic {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) : A = B := by
  have hp (x y : I → ℝ) : x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y) := by
    have hxy := h (x + y)
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add] at hxy
    rw [hA.dotProduct_mulVec_comm (x := y) (y := x), hB.dotProduct_mulVec_comm (x := y) (y := x)] at hxy
    linarith only [hxy, h x, h y]
  ext i j
  simpa only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply] using hp (Pi.single i 1) (Pi.single j 1)

theorem flatScorePrecision_eq_open_bulk_add_boundary {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    flatScorePrecision q (n + 1) = quadraticOpenBulkPrecision q n +
      ((2 * q - 1) / 9) • Matrix.vecMulVec (openIncrementClosingDirection n) (openIncrementClosingDirection n) := by
  let d := openIncrementClosingDirection n
  let δ := 1 - q
  have hδ : 0 < δ := sub_pos.mpr hq'
  have hδ₁ : δ ≤ 1 := sub_le_self _ hq
  have hb : q ≤ 1 - δ := by unfold δ; linarith
  have hR := Matrix.isHermitian_iff_isSymm.mp (posDef_flatScorePrecision hq hδ hδ₁ hb (n + 1)).isHermitian
  have hO := Matrix.isHermitian_iff_isSymm.mp (posDef_quadraticOpenBulkPrecision hq hq' n).isHermitian
  have hD : (Matrix.vecMulVec d d).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  apply eq_of_isSymm_same_quadratic hR (hO.add (hD.smul _))
  intro x
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    quadraticOpenBulkPrecision_dotProduct, Matrix.vecMulVec_mulVec, dotProduct_smul]
  have he : x ⬝ᵥ (flatScorePrecision q (n + 1) *ᵥ x) = 2 * quadraticRingEnergy q x := by
    rw [flatScorePrecision_mulVec, quadraticRingEnergy]
    change (∑ i, x i * flatScoreLinear q (n + 1) x i) = _
    ring
  rw [he, quadraticRingEnergy_eq, ring_increment_difference_squares]
  rw [dotProduct_comm x d]
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, d]
  ring

end NHBandPoisson
