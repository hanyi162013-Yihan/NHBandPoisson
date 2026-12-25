module

public import NHBandPoisson.RevisedOpenMatrix

/-! On a path the edge signs can be chosen consistently. Conjugating by
their diagonal matrix carries the Z matrix back to the original pencil and
preserves the absolute values of every adjugate coefficient. -/

@[expose] public noncomputable section

open Matrix MvPolynomial
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {I E : Type*}

theorem sign_sequence (B : Fin n → Block) :
    ∃ u : Fin (n+1) → ℝ, (∀ e, |u e| = 1) ∧
      ∀ k, (u k.castSucc * u k.succ) * (-|(B k).b|) = (B k).b := by
  let r := fun k ↦ if (B k).b ≤ 0 then (1 : ℝ) else -1
  let u := prefixRatio r
  have hu (e) : |u e| = 1 := by
    unfold u prefixRatio
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro k _
    unfold r
    split_ifs <;> simp
  refine ⟨u, hu, fun k ↦ ?_⟩
  have h : u k.castSucc * u k.castSucc = 1 := by
    rw [← sq, ← sq_abs, hu, one_pow]
  rw [show u k.succ = u k.castSucc * r k from prefixRatio_step _ _, ← mul_assoc, h, one_mul]
  unfold r
  split
  · next hb => rw [abs_of_nonpos hb, neg_neg, one_mul]
  · next hb => rw [abs_of_pos (not_le.mp hb), neg_mul_neg, one_mul]

theorem Block.entry_sign (B : Block) (k : Fin n) (u : Fin (n+1) → ℝ)
    (hu : ∀ e, |u e| = 1) (hk : u k.castSucc * u k.succ * (-|B.b|) = B.b)
    (i j : Fin (n+1)) :
    B.entry k i j = (u i * u j) * B.zForm.entry k i j := by
  have h (e) : u e * u e = 1 := by rw [← sq, ← sq_abs, hu, one_pow]
  have hne : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
  have hk' : u k.succ * u k.castSucc * (-|B.b|) = B.b := by rw [mul_comm (u k.succ), hk]
  unfold entry zForm
  by_cases hi : i = k.castSucc
  · subst i
    by_cases hj : j = k.castSucc
    · simp [hj,hne,h]
    by_cases hj' : j = k.succ
    · simp [hj',hne.symm,hk]
    · simp [hj,hj']
  by_cases hi' : i = k.succ
  · subst i
    by_cases hj : j = k.castSucc
    · simp [hj,hne,hne.symm,hk']
    by_cases hj' : j = k.succ
    · simp [hj',hne.symm,h]
    · simp [hj,hj',hne.symm]
  · simp [hi,hi']

variable [Fintype E] [DecidableEq E]

theorem conjugate_involution {R : Type*} [CommRing R] (M D : Matrix E E R)
    (h : D * D = 1) :
    (D * M * D).det = M.det ∧ (D * M * D).adjugate = D * M.adjugate * D := by
  have hd : D.det * D.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have ha : D.adjugate = D.det • D := by
    calc
      _ = D.adjugate * (D * D) := by rw [h, Matrix.mul_one]
      _ = D.det • D := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
        Matrix.one_mul]
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hd, one_mul]
  · rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ha, ← Matrix.mul_assoc,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd, one_smul]

theorem conjugate_sign {M K : Matrix E E (MvPolynomial I ℝ)} (u : E → ℝ)
    (hu : ∀ i, |u i| = 1)
    (hk : ∀ i j, K i j = C (u i * u j) * M i j) :
    K.det = M.det ∧ ∀ i j m, |(K.adjugate i j).coeff m| = |(M.adjugate i j).coeff m| := by
  let D : Matrix E E (MvPolynomial I ℝ) := diagonal fun i ↦ C (u i)
  have hd : D * D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← map_mul, ← sq, ← sq_abs, hu, one_pow, map_one]
  have he (A : Matrix E E (MvPolynomial I ℝ)) (i j) :
      (D * A * D) i j = C (u i * u j) * A i j := by
    unfold D
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, map_mul, mul_right_comm]
  rw [show K = D * M * D from Matrix.ext fun i j ↦ (hk i j).trans (he _ _ _).symm]
  obtain ⟨hdet, hadj⟩ := conjugate_involution M D hd
  refine ⟨hdet, fun i j m ↦ ?_⟩
  rw [hadj, he, coeff_C_mul, abs_mul, abs_mul, hu, hu, one_mul, one_mul]

omit [DecidableEq E] [Fintype E] in
theorem edge_sign (w : Fin (n+1) → MvPolynomial I ℝ) (B : Fin (n+1) → Block) :
    let K := edgeMatrix w B
    let M := edgeMatrix w (Block.zForm ∘ B)
    K.det = M.det ∧ ∀ i j m, |(K.adjugate i j).coeff m| = |(M.adjugate i j).coeff m| := by
  obtain ⟨u,hu,hk⟩ := sign_sequence B
  apply conjugate_sign (u ∘ center) (fun e ↦ hu _)
  intro i j
  simp only [edgeMatrix_eq, fullMatrix, Matrix.submatrix_apply, Matrix.of_apply,
    Function.comp_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [(B k).entry_sign k u hu (hk k), map_mul, mul_left_comm]

end NHBandPoisson.RevisedOpen
