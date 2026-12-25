module

public import NHBandPoisson.SpectralColumnMoment
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Factor a mixed determinant whose rows are confined to their label fibers. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [LinearOrder B]

/-- The moment on a single label fiber. -/
def labelMinorMoments (M : I → Matrix I I ℂ) (block : I → B) (b : B) (i : {j // block j = b}) :
    Matrix {j // block j = b} {j // block j = b} ℂ :=
  (M i.val).submatrix Subtype.val Subtype.val

/-- Independent Gram selections split over label blocks, including blocks
of different sizes or with no rows. -/
theorem determinantMoment_factor_labels (M : I → Matrix I I ℂ) (block : I → B)
    (hM : ∀ i, (M i).PosSemidef)
    (hs : ∀ i j k, block j ≠ block i ∨ block k ≠ block i → M i j k = 0) :
    (determinantMoment M).re = ∏ b, (determinantMoment (labelMinorMoments M block b)).re := by
  let F (b : B) := {j : I // block j = b}
  let J (i : I) := F (block i)
  let MI (i : I) : Matrix (J i) (J i) ℂ := (M i).submatrix Subtype.val Subtype.val
  choose G hG using fun i ↦ exists_gram_of_posSemidef (MI i) ((hM i).submatrix Subtype.val)
  let A (i : I) : Matrix I (J i) ℂ :=
    Matrix.of fun j c ↦ if h : block j = block i then G i ⟨j, h⟩ c else 0
  have hA (i : I) : M i = A i * (A i)ᴴ := by
    ext j k
    by_cases hj : block j = block i
    · by_cases hk : block k = block i
      · have h := congrFun (congrFun (hG i) (⟨j, hj⟩ : J i)) (⟨k, hk⟩ : J i)
        simpa only [MI, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          A, Matrix.of_apply, dite_eq_left hj, dite_eq_left hk] using h
      · simp [hs i j k (Or.inr hk), A, Matrix.mul_apply, Matrix.conjTranspose_apply, hk]
    · simp [hs i j k (Or.inl hj), A, Matrix.mul_apply, hj]
  let P (f : ∀ i : I, J i) : Matrix I I ℂ := Matrix.of fun i j ↦ A i j (f i)
  let Q (b : B) (f : ∀ i : F b, J i.val) : Matrix (F b) (F b) ℂ :=
    Matrix.of fun i j ↦ A i.val j.val (f i)
  have hP (f : ∀ i : I, J i) : (P f).det = ∏ b, (Q b (fun i ↦ f i.val)).det := by
    have hh : (P f).BlockTriangular block := by
      intro i j h
      have he : block j ≠ block i := ne_of_lt h
      simp [P, A, he]
    exact hh.det_fintype
  let e : (∀ i : I, J i) ≃ (∀ b : B, ∀ i : F b, J i.val) :=
    { toFun := fun f b i ↦ f i.val
      invFun := fun g i ↦ g (block i) ⟨i, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        intro g
        funext b i
        rcases i with ⟨i, rfl⟩
        rfl }
  have hq (b : B) :
      (∑ f : ∀ i : F b, J i.val, ‖(Q b f).det‖ ^ 2) =
        (determinantMoment (labelMinorMoments M block b)).re := by
    let A' (i : F b) : Matrix (F b) (J i.val) ℂ :=
      (A i.val).submatrix Subtype.val id
    have h : labelMinorMoments M block b = fun i ↦ A' i * (A' i)ᴴ := by
      funext i
      ext j k
      simp only [labelMinorMoments, hA, A', Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, id_eq]
    rw [h, determinantMoment_gram_re]
    rfl
  calc
    _ = ∑ f : ∀ i : I, J i, ‖(P f).det‖ ^ 2 := by
      rw [show M = _ from funext hA, determinantMoment_gram_re]
    _ = ∑ f : ∀ i : I, J i, ∏ b, ‖(Q b (e f b)).det‖ ^ 2 := by
      simp only [hP, norm_prod, ← Finset.prod_pow, e, Equiv.coe_fn_mk]
    _ = ∑ f : ∀ b : B, ∀ i : F b, J i.val, ∏ b, ‖(Q b (f b)).det‖ ^ 2 := by
      exact Equiv.sum_comp e (fun f ↦ ∏ b, ‖(Q b (f b)).det‖ ^ 2)
    _ = _ := by
      let g (b : B) (f : ∀ i : F b, J i.val) := ‖(Q b f).det‖ ^ 2
      change (∑ f : ∀ b : B, ∀ i : F b, J i.val, ∏ b, g b (f b)) = _
      calc
        _ = ∏ b, ∑ f, g b f := (Fintype.prod_sum g).symm
        _ = _ := Finset.prod_congr rfl fun b _ ↦ hq b

end NHBandPoisson
