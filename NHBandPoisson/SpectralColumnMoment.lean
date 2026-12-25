module

public import NHBandPoisson.DeterminantPositivity
public import NHBandPoisson.OneColumnCauchyBinet
public import Mathlib.Data.Fin.Tuple.Basic

/-! An upper bound obtained by expanding the determinant in its spectral column. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace NHBandPoisson

/-- Determinant moments of the minors obtained by removing one row and one column. -/
noncomputable def minorRowMoments {n : ℕ} (M : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (r c : Fin (n + 1)) (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  (M (r.succAbove i)).submatrix c.succAbove c.succAbove

theorem determinantMoment_gram_re {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} [∀ i, Fintype (J i)]
    (A : ∀ i, Matrix I (J i) ℂ) :
    (determinantMoment (fun i ↦ A i * (A i)ᴴ)).re =
      ∑ f : ∀ i, J i, ‖(Matrix.of fun i j ↦ A i j (f i)).det‖ ^ 2 := by
  rw [determinantMoment_gram, Complex.re_sum]
  simp only [Complex.ofReal_re]

private theorem re_gram_row_diag {I J : Type*} [Fintype J] (A : Matrix I J ℂ) (i : I) :
    ((A * Aᴴ) i i).re = ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem gram_minorRowMoments {n : ℕ} (A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (r c : Fin (n + 1)) :
    minorRowMoments (fun i ↦ A i * (A i)ᴴ) r c =
      fun i ↦ (A (r.succAbove i)).submatrix c.succAbove id *
        ((A (r.succAbove i)).submatrix c.succAbove id)ᴴ := by
  funext i
  ext j k
  simp only [minorRowMoments, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]

/-- Upper bound from expanding the spectral column and using Cauchy--Schwarz.
The cofactor of each row is independent of the entry selected in that row. -/
theorem determinantMoment_le_spectral_column_sum {n : ℕ}
    (M : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hM : ∀ i, (M i).PosSemidef) (c : Fin (n + 1)) :
    (determinantMoment M).re ≤
      (n + 1 : ℝ) * ∑ r : Fin (n + 1),
        (M r c c).re * (determinantMoment (minorRowMoments M r c)).re := by
  choose A hA using fun i ↦ exists_gram_of_posSemidef (M i) (hM i)
  have hM' : M = (fun i ↦ A i * (A i)ᴴ) := funext hA
  rw [hM', determinantMoment_gram_re]
  let I := Fin (n + 1)
  let Q (f : I → I) : Matrix I I ℂ := Matrix.of fun i j ↦ A i j (f i)
  let P (f : I → I) (r : I) : ℝ :=
    ‖A r c (f r)‖ ^ 2 * ‖((Q f).submatrix r.succAbove c.succAbove).det‖ ^ 2
  have hbound (f : I → I) : ‖(Q f).det‖ ^ 2 ≤ (n + 1 : ℝ) * ∑ r, P f r := by
    rw [Matrix.det_succ_column]
    have h := norm_sum_sq_le_card_mul_sum_norm_sq
      (fun r : I ↦ (-1 : ℂ) ^ (r + c : ℕ) * Q f r c * ((Q f).submatrix r.succAbove c.succAbove).det)
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one, Q, Matrix.of_apply, I, P] using h
  have hprod (r : I) :
      (∑ f : I → I, P f r) =
        ((A r * (A r)ᴴ) c c).re *
          (determinantMoment (minorRowMoments (fun i ↦ A i * (A i)ᴴ) r c)).re := by
    let e := Fin.insertNthEquiv (fun _ : I ↦ I) r
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, gram_minorRowMoments,
      determinantMoment_gram_re, re_gram_row_diag, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    unfold P
    let g := Fin.insertNth (α := fun _ : I ↦ I) r v f
    have hg : g r = v := Fin.insertNth_apply_same (α := fun _ : I ↦ I) r v f
    change ‖A r c (g r)‖ ^ 2 * ‖((Q g).submatrix r.succAbove c.succAbove).det‖ ^ 2 = _
    rw [hg]
    have he : (Q g).submatrix r.succAbove c.succAbove =
        Matrix.of (fun i j ↦ ((A (r.succAbove i)).submatrix c.succAbove id) j (f i)) := by
      ext i j
      simp only [g, Q, Matrix.submatrix_apply, Matrix.of_apply, Fin.insertNth_apply_succAbove, id_eq]
    rw [he]
  change (∑ f : I → I, ‖(Q f).det‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ f : I → I, (n + 1 : ℝ) * ∑ r, P f r := Finset.sum_le_sum fun f _ ↦ hbound f
    _ = (n + 1 : ℝ) * ∑ r, ∑ f : I → I, P f r := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by simp only [hprod]; rfl

end NHBandPoisson
