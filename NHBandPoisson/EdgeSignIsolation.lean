module

public import NHBandPoisson.EdgeMomentComparison
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Isolating a deleted-bond minor by averaging the bond's two signs. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

/-- The diagonal multiplier that reverses the sign of the coordinate (e). -/
def edgeSign {n : ℕ} (e j : Fin (n + 1)) : ℂ := if j = e then -1 else 1

/-- A unitary that changes the sign of one bond coordinate. -/
def edgeFlip {n : ℕ} (e : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (edgeSign e)

theorem edgeFlip_conjTranspose {n : ℕ} (e : Fin (n + 1)) : (edgeFlip e)ᴴ = edgeFlip e := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases h : i = e <;> simp [edgeFlip, edgeSign, h, Matrix.conjTranspose_apply]
  · simp [edgeFlip, Matrix.conjTranspose_apply, hij, Ne.symm hij]

theorem edgeFlip_mul_self {n : ℕ} (e : Fin (n + 1)) : edgeFlip e * edgeFlip e = 1 := by
  rw [edgeFlip, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : i = e <;> simp [edgeSign, h]

private theorem prod_edgeSign_deleted {n : ℕ} (e d : Fin (n + 1)) :
    (∏ j, edgeSign e (d.succAbove j)) = if d = e then 1 else -1 := by
  by_cases hed : d = e
  · subst d
    simp [edgeSign, Fin.succAbove_ne]
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hed : e ≠ d)
    rw [Finset.prod_eq_single i]
    · simp [edgeSign, hi, hed]
    · intro j _ hji
      have hje : d.succAbove j ≠ e := by rw [← hi]; exact fun h ↦ hji (d.succAbove_right_injective h)
      simp [edgeSign, hje]
    · simp

private theorem det_flip_deleted {n : ℕ} (X : Matrix (Fin n) (Fin (n + 1)) ℂ)
    (e d : Fin (n + 1)) :
    ((X * edgeFlip e).submatrix id d.succAbove).det =
      (X.submatrix id d.succAbove).det * (if d = e then 1 else -1) := by
  have h : (X * edgeFlip e).submatrix id d.succAbove =
      X.submatrix id d.succAbove * Matrix.diagonal (fun j ↦ edgeSign e (d.succAbove j)) := by
    ext i j
    simp only [Matrix.submatrix_apply, edgeFlip, Matrix.mul_diagonal, id_eq]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, prod_edgeSign_deleted]

/-- Given a sign flip of one bond, the average of the two squared determinants
controls the squared term omitting that bond. -/
theorem norm_det_deleted_mul_sq_le_sign_average {n : ℕ}
    (X : Matrix (Fin n) (Fin (n + 1)) ℂ) (B : Matrix (Fin (n + 1)) (Fin n) ℂ)
    (e : Fin (n + 1)) :
    ‖(X.submatrix id e.succAbove).det‖ ^ 2 * ‖(B.submatrix e.succAbove id).det‖ ^ 2 ≤
      (‖(X * B).det‖ ^ 2 + ‖(X * edgeFlip e * B).det‖ ^ 2) / 2 := by
  let a (d : Fin (n + 1)) := (X.submatrix id d.succAbove).det * (B.submatrix d.succAbove id).det
  let b := ∑ d ∈ Finset.univ.erase e, a d
  have h₁ : (X * B).det = a e + b := by
    rw [det_mul_eq_sum_deleted_column, ← Finset.sum_erase_add _ a (Finset.mem_univ e)]
    exact add_comm _ _
  have h₂ : (X * edgeFlip e * B).det = a e - b := by
    rw [det_mul_eq_sum_deleted_column]
    simp only [det_flip_deleted]
    let f (d : Fin (n + 1)) := (X.submatrix id d.succAbove).det *
      (if d = e then 1 else -1) * (B.submatrix d.succAbove id).det
    change (∑ d, f d) = _
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ e)]
    have hf : (∑ d ∈ Finset.univ.erase e, f d) = -b := by
      rw [show -b = ∑ d ∈ Finset.univ.erase e, -a d by simp [b]]
      apply Finset.sum_congr rfl
      intro d hd
      simp [f, a, (Finset.mem_erase.mp hd).1]
    rw [hf]
    simp [f, a, sub_eq_add_neg, add_comm]
  have hp := parallelogram_law_with_norm ℂ (a e) b
  rw [h₁, h₂, hp]
  have ha : ‖a e‖ ^ 2 = ‖(X.submatrix id e.succAbove).det‖ ^ 2 * ‖(B.submatrix e.succAbove id).det‖ ^ 2 := by
    simp [a, mul_pow]
  rw [← ha]
  linarith only [sq_nonneg ‖b‖]

/-- Average a covariance with its conjugate under reversal of a bond. -/
noncomputable def symmetrizeEdgeMoment {n : ℕ} (e : Fin (n + 1))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / 2 : ℝ) • (M + edgeFlip e * M * edgeFlip e)

theorem symmetrizeEdgeMoment_posSemidef {n : ℕ}
    (e : Fin (n + 1)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hM : M.PosSemidef) :
    (symmetrizeEdgeMoment e M).PosSemidef := by
  unfold symmetrizeEdgeMoment
  apply Matrix.PosSemidef.smul _ (by norm_num)
  apply hM.add
  simpa only [edgeFlip_conjTranspose] using hM.mul_mul_conjTranspose_same (edgeFlip e)

theorem symmetrizeEdgeMoment_flip {n : ℕ} (e : Fin (n + 1))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    edgeFlip e * symmetrizeEdgeMoment e M * edgeFlip e = symmetrizeEdgeMoment e M := by
  unfold symmetrizeEdgeMoment
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1
  have hh : edgeFlip e * (edgeFlip e * M * edgeFlip e) * edgeFlip e = M := by
    calc
      _ = (edgeFlip e * edgeFlip e) * M * (edgeFlip e * edgeFlip e) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [edgeFlip_mul_self, Matrix.one_mul, Matrix.mul_one]
  simpa only [hh] using add_comm (edgeFlip e * M * edgeFlip e) M

theorem symmetrizeEdgeMoment_deleted {n : ℕ} (e : Fin (n + 1))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (symmetrizeEdgeMoment e M).submatrix e.succAbove e.succAbove = M.submatrix e.succAbove e.succAbove := by
  ext j k
  simp only [symmetrizeEdgeMoment, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, edgeFlip,
    Matrix.mul_diagonal, Matrix.diagonal_mul, edgeSign, Fin.succAbove_ne, ite_false, one_mul, mul_one,
    Complex.real_smul]
  push_cast
  ring

/-- The mixed moment after bond symmetrization controls each corresponding
deleted-column minor with its exact incidence coefficient. -/
theorem determinantMoment_deletedEdge_le_symmetrized {n : ℕ}
    (M : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hM : ∀ i, (M i).PosSemidef) (B : Matrix (Fin (n + 1)) (Fin n) ℂ) (e : Fin (n + 1)) :
    ‖(B.submatrix e.succAbove id).det‖ ^ 2 * (determinantMoment (deleteEdgeMoments M e)).re ≤
      (determinantMoment (transformEdgeMoments (fun i ↦ symmetrizeEdgeMoment e (M i)) B)).re := by
  let S := edgeFlip e
  let N (i : Fin n) := symmetrizeEdgeMoment e (M i)
  choose A hA using fun i ↦ exists_gram_of_posSemidef (N i) (symmetrizeEdgeMoment_posSemidef e (M i) (hM i))
  have hA' (i : Fin n) : N i = (S * A i) * (S * A i)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    change _ = (S * A i) * ((A i)ᴴ * (edgeFlip e)ᴴ)
    rw [edgeFlip_conjTranspose]
    calc
      _ = S * N i * S := (symmetrizeEdgeMoment_flip e (M i)).symm
      _ = _ := by rw [hA i]; simp only [Matrix.mul_assoc, S]
  let I := Fin (n + 1)
  let X (f : Fin n → I) : Matrix (Fin n) I ℂ := Matrix.of fun i j ↦ A i j (f i)
  have hX (G : Fin n → Matrix I I ℂ) (f : Fin n → I) :
      Matrix.of (fun i j ↦ (Bᵀ * G i) j (f i)) =
        (Matrix.of (fun i j ↦ G i j (f i))) * B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hSX (f : Fin n → I) :
      Matrix.of (fun i j ↦ (S * A i) j (f i)) = X f * S := by
    ext i j
    simp only [S, edgeFlip, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, X]
    exact mul_comm _ _
  have hnorm : (determinantMoment (transformEdgeMoments N B)).re =
      ∑ f : Fin n → I, ‖(X f * B).det‖ ^ 2 := by
    rw [show N = _ from funext hA, transformEdgeMoments_gram, determinantMoment_gram_re]
    simp only [hX, X]
    rfl
  have hnorm' : (determinantMoment (transformEdgeMoments N B)).re =
      ∑ f : Fin n → I, ‖(X f * S * B).det‖ ^ 2 := by
    rw [show N = _ from funext hA', transformEdgeMoments_gram, determinantMoment_gram_re]
    simp only [hX]
    apply Finset.sum_congr rfl
    intro f _
    rw [hSX f]
  have hdel : (determinantMoment (deleteEdgeMoments M e)).re =
      ∑ f : Fin n → I, ‖((X f).submatrix id e.succAbove).det‖ ^ 2 := by
    have hd : deleteEdgeMoments N e = deleteEdgeMoments M e :=
      funext fun i ↦ symmetrizeEdgeMoment_deleted e (M i)
    rw [← hd, show N = _ from funext hA, deleteEdgeMoments_gram, determinantMoment_gram_re]
    rfl
  change _ ≤ (determinantMoment (transformEdgeMoments N B)).re
  rw [hdel, Finset.mul_sum]
  calc
    _ ≤ ∑ f : Fin n → I, (‖(X f * B).det‖ ^ 2 + ‖(X f * S * B).det‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro f _
      rw [mul_comm]
      exact norm_det_deleted_mul_sq_le_sign_average (X f) B e
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← hnorm, ← hnorm']
      ring

end NHBandPoisson
