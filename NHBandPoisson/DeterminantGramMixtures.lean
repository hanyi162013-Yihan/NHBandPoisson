module

public import NHBandPoisson.SpectralColumnMoment
public import NHBandPoisson.NonnegativeLogConvex

/-! Mixed determinants of positive finite Gram mixtures preserve the mass inequality. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Gram mixture of one row, with arbitrary finite feature labels. -/
noncomputable def rowGramMixture {T : Type*} [Fintype T] (w : T → ℝ) (u : T → I → ℂ) :
    Matrix I I ℂ :=
  ∑ t, w t • Matrix.vecMulVec (u t) (star (u t))

/-- With nonnegative weights, the mixed determinant is a nonnegative sum
of monomials in the weights, with squared determinants as coefficients. -/
theorem determinantMoment_gramMixtures_re {T : I → Type*} [∀ i, Fintype (T i)]
    (w : ∀ i, T i → ℝ) (hw : ∀ i t, 0 ≤ w i t) (u : ∀ i, T i → I → ℂ) :
    (determinantMoment (fun i ↦ rowGramMixture (w i) (u i))).re =
      ∑ f : ∀ i, T i, (∏ i, w i (f i)) *
        ‖(Matrix.of fun i j ↦ u i (f i) j).det‖ ^ 2 := by
  let A (i : I) : Matrix I (T i) ℂ := Matrix.of fun j t ↦ (Real.sqrt (w i t) : ℂ) * u i t j
  have hA : (fun i ↦ rowGramMixture (w i) (u i)) = fun i ↦ A i * (A i)ᴴ := by
    funext i
    ext j k
    simp only [rowGramMixture, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.star_def, Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      A, Matrix.of_apply, map_mul, Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro t _
    have hsq : (Real.sqrt (w i t) : ℂ) ^ 2 = (w i t : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hw i t)]
    rw [← hsq]
    ring
  rw [hA, determinantMoment_gram_re]
  apply Finset.sum_congr rfl
  intro f _
  let Q : Matrix I I ℂ := Matrix.of fun i j ↦ u i (f i) j
  let s (i : I) := (Real.sqrt (w i (f i)) : ℂ)
  have h : (Matrix.of fun i j ↦ A i j (f i)) = Matrix.diagonal s * Q := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Q, s, A]
  rw [h, Matrix.det_mul, norm_mul, mul_pow, Matrix.det_diagonal, norm_prod, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [s, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i (f i))]

/-- The rowwise weights' midpoint inequalities pass to the numerator of
the mixed determinant. -/
theorem determinantMoment_gramMixtures_logConvex {E : Type*} [AddCommGroup E]
    {T : I → Type*} [∀ i, Fintype (T i)] (w : E → ∀ i, T i → ℝ)
    (hw : ∀ i t, NonnegativeMidpointLogConvex (fun x ↦ w x i t)) (u : ∀ i, T i → I → ℂ) :
    NonnegativeMidpointLogConvex (fun x ↦
      (determinantMoment (fun i ↦ rowGramMixture (w x i) (u i))).re) := by
  have h : (fun x ↦ (determinantMoment (fun i ↦ rowGramMixture (w x i) (u i))).re) =
      fun x ↦ ∑ f : ∀ i, T i, (∏ i, w x i (f i)) * ‖(Matrix.of fun i j ↦ u i (f i) j).det‖ ^ 2 := by
    funext x
    exact determinantMoment_gramMixtures_re (w x) (fun i t ↦ (hw i t).1 x) u
  rw [h]
  apply NonnegativeMidpointLogConvex.sum
  intro f _
  exact (NonnegativeMidpointLogConvex.prod _ _ (fun i _ ↦ hw i (f i))).mul
    (NonnegativeMidpointLogConvex.const (sq_nonneg _))

end NHBandPoisson
