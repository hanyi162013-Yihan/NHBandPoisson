module

public import NHBandPoisson.CrossoverCholeskyModularCharacter
public import NHBandPoisson.GaussianComplexMatrixRealification

/-! Left translation in lower-triangular coordinates has an explicit
triangular Jacobian. Log diagonal coordinates contribute identity blocks. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

def crossoverCholeskyLeftStrictComplexMatrix {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (FlagLowerEntry k) (FlagLowerEntry k) ℂ :=
  fun p q ↦ if p.1 = q.1 then H p.2 q.2 else 0

def crossoverCholeskyLeftStrictMatrix {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (FlagLowerEntry k × Fin 2) (FlagLowerEntry k × Fin 2) ℝ :=
  gaussianComplexMatrixRealification (crossoverCholeskyLeftStrictComplexMatrix H)

private theorem crossoverCholeskyLeftStrictComplexMatrix_apply_vec {k : ℕ}
    (H X : Matrix (Fin k) (Fin k) ℂ) (hX : ∀ i j, i ≤ j → X i j = 0)
    (p : FlagLowerEntry k) :
    (crossoverCholeskyLeftStrictComplexMatrix H).mulVec (fun q ↦ X q.2 q.1) p =
      (H * X) p.2 p.1 := by
  classical
  let j := p.1
  let i : Fin k := p.2
  have hCol (a : Fin k) :
      (∑ b : {b : Fin k // a < b}, (if j = a then H i b else 0) * X b a) =
        if j = a then (∑ b : {b : Fin k // a < b}, H i b * X b a) else 0 := by
    by_cases h : j = a <;> simp [h]
  change (crossoverCholeskyLeftStrictComplexMatrix H).mulVec _ p = (H * X) i j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, crossoverCholeskyLeftStrictComplexMatrix,
    Matrix.mul_apply, ← show j = p.1 from rfl, ← show i = (p.2 : Fin k) from rfl, hCol]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
    have hFilter : (∑ b : {b : Fin k // j < b}, H i b * X b j) =
        ∑ b ∈ Finset.univ.filter (j < ·), H i b * X b j :=
      (Finset.sum_subtype (Finset.univ.filter (j < ·)) (fun b ↦ by simp)
        (fun b ↦ H i b * X b j)).symm
    rw [hFilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : j < b
    · rw [ite_eq_left hb]
    · rw [ite_eq_right hb, hX b j (le_of_not_gt hb), mul_zero]
  · intro a _ ha
    rw [ite_eq_right ha.symm]
  · simp

theorem crossoverCholeskyLeftStrictMatrix_apply_vec {k : ℕ} (H X : Matrix (Fin k) (Fin k) ℂ)
    (hX : ∀ i j, i ≤ j → X i j = 0) :
    (crossoverCholeskyLeftStrictMatrix H).mulVec (crossoverCholeskyLowerReadout X) =
      crossoverCholeskyLowerReadout (H * X) := by
  let A := crossoverCholeskyLeftStrictComplexMatrix H
  let B : Matrix (FlagLowerEntry k) (Fin 1) ℂ := fun p _ ↦ X p.2 p.1
  let c : Fin 1 × Fin 2 := (0, 0)
  have hAB (p : FlagLowerEntry k) : (A * B) p c.1 = (H * X) p.2 p.1 :=
    crossoverCholeskyLeftStrictComplexMatrix_apply_vec H X hX p
  have hB (p : FlagLowerEntry k × Fin 2) :
      gaussianComplexMatrixRealification B p c = crossoverCholeskyLowerReadout X p := by
    by_cases hp : p.2 = 0 <;> simp [gaussianComplexMatrixRealification, B, c,
      crossoverCholeskyLowerReadout, hp]
  funext p
  calc
    _ = (gaussianComplexMatrixRealification A * gaussianComplexMatrixRealification B) p c := by
      simp only [crossoverCholeskyLeftStrictMatrix, A, Matrix.mulVec, dotProduct, Matrix.mul_apply, hB]
    _ = gaussianComplexMatrixRealification (A * B) p c :=
      congrArg (fun M : Matrix _ _ ℝ ↦ M p c) (gaussianComplexMatrixRealification_mul A B).symm
    _ = _ := by
      by_cases hp : p.2 = 0 <;>
        simp [gaussianComplexMatrixRealification, c, crossoverCholeskyLowerReadout, hAB, hp]

private def crossoverCholeskyRowIndex {k : ℕ} (i : Fin k) :
    {p : FlagLowerEntry k × Fin 2 // (p.1.2 : Fin k) = i} ≃ Fin i.val × Fin 2 where
  toFun p := (⟨p.1.1.1.val, by
    have h := p.1.1.2.property
    rw [p.2] at h
    exact h⟩, p.1.2)
  invFun q := ⟨(⟨⟨q.1.val, q.1.isLt.trans i.isLt⟩, ⟨i, q.1.isLt⟩⟩, q.2), rfl⟩
  left_inv := by rintro ⟨⟨⟨j, r, hj⟩, d⟩, h⟩; change r = i at h; subst r; rfl
  right_inv := by intro q; rfl

theorem det_crossoverCholeskyLeftStrictMatrix {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ)
    (hLow : H.IsLowerTriangular) (s : Fin k → ℝ) (hDiag : ∀ i, H i i = (Real.exp (s i) : ℂ)) :
    (crossoverCholeskyLeftStrictMatrix H).det = Real.exp (∑ i, 2 * (i.val : ℝ) * s i) := by
  classical
  let row (p : FlagLowerEntry k × Fin 2) : (Fin k)ᵒᵈ := OrderDual.toDual p.1.2.val
  let R := crossoverCholeskyLeftStrictMatrix H
  have hBlock : R.BlockTriangular row := by
    intro p q hpq
    have hZero : H p.1.2 q.1.2 = 0 := hLow hpq
    simp [R, crossoverCholeskyLeftStrictMatrix, crossoverCholeskyLeftStrictComplexMatrix,
      gaussianComplexMatrixRealification, hZero]
  rw [hBlock.det_fintype]
  have hDiagBlock (i : (Fin k)ᵒᵈ) :
      R.toSquareBlock row i = Matrix.diagonal (fun _ ↦ Real.exp (s (OrderDual.ofDual i))) := by
    ext p q
    have hp : (p.val.1.2 : Fin k) = OrderDual.ofDual i := p.property
    have hq : (q.val.1.2 : Fin k) = OrderDual.ofDual i := q.property
    let e := crossoverCholeskyRowIndex (OrderDual.ofDual i)
    have hEq : p = q ↔ p.val.1.1 = q.val.1.1 ∧ p.val.2 = q.val.2 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨hCol, hRe⟩
        apply e.injective
        apply Prod.ext
        · apply Fin.ext
          change p.val.1.1.val = q.val.1.1.val
          exact congrArg (fun j : Fin k ↦ j.val) hCol
        · exact hRe
    change R p.val q.val = Matrix.diagonal (fun _ ↦ Real.exp (s (OrderDual.ofDual i))) p q
    simp only [R, crossoverCholeskyLeftStrictMatrix, crossoverCholeskyLeftStrictComplexMatrix,
      gaussianComplexMatrixRealification,
      Matrix.diagonal_apply, hp, hq, hDiag, hEq]
    by_cases hCol : p.val.1.1 = q.val.1.1 <;> by_cases hRe : p.val.2 = q.val.2 <;>
      simp only [hCol, hRe, ite_true, ite_false, true_and, false_and, and_false,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, neg_zero, ite_self]
  simp_rw [hDiagBlock, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hCard : Fintype.card {p // row p = i} = 2 * (OrderDual.ofDual i).val := by
    have h := Fintype.card_congr (crossoverCholeskyRowIndex (OrderDual.ofDual i))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h
    exact h
  rw [hCard, ← Real.exp_nat_mul]
  congr 1
  push_cast
  rfl

theorem det_crossoverCholeskyLeftLogChart {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ)
    (hLow : H.IsLowerTriangular) (s : Fin k → ℝ) (hDiag : ∀ i, H i i = (Real.exp (s i) : ℂ))
    (C : Matrix (FlagLowerEntry k × Fin 2) (Fin k) ℝ) :
    (Matrix.fromBlocks 1 0 C (crossoverCholeskyLeftStrictMatrix H)).det =
      Real.exp (∑ i, 2 * (i.val : ℝ) * s i) := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    det_crossoverCholeskyLeftStrictMatrix H hLow s hDiag]

/-- Pulling a tangent metric back to log Cholesky coordinates multiplies
its volume by the reciprocal of the left translation determinant. -/
theorem sqrt_det_crossoverCholeskyLeftLogChart_metric {k : ℕ}
    (H : Matrix (Fin k) (Fin k) ℂ) (hLow : H.IsLowerTriangular)
    (s : Fin k → ℝ) (hDiag : ∀ i, H i i = (Real.exp (s i) : ℂ))
    (C : Matrix (FlagLowerEntry k × Fin 2) (Fin k) ℝ)
    (G : Matrix (Fin k ⊕ (FlagLowerEntry k × Fin 2))
      (Fin k ⊕ (FlagLowerEntry k × Fin 2)) ℝ) (hG : 0 ≤ G.det) :
    let J := Matrix.fromBlocks 1 0 C (crossoverCholeskyLeftStrictMatrix H)
    Real.sqrt ((J⁻¹)ᵀ * G * J⁻¹).det =
      Real.sqrt G.det * Real.exp (-(∑ i, 2 * (i.val : ℝ) * s i)) := by
  intro J
  have hJ : J.det = Real.exp (∑ i, 2 * (i.val : ℝ) * s i) :=
    det_crossoverCholeskyLeftLogChart H hLow s hDiag C
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, hJ, ← Real.exp_neg]
  rw [show ∀ a b : ℝ, a * b * a = b * a ^ 2 by intros; ring,
    Real.sqrt_mul hG, Real.sqrt_sq (Real.exp_nonneg _)]

end NHBandPoisson
