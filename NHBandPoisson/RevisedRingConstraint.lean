module

public import NHBandPoisson.RevisedRingPencil
public import NHBandPoisson.RevisedRingForms

/-! The determinant interpretation of [u] in (C.6). A unit pivot in
the constraint vector gives an explicit unimodular shear. Deleting the
pivot after this change of coordinates preserves positive semidefiniteness. -/

@[expose] public noncomputable section

open Matrix Polynomial Finset

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def constraintShear (i : Fin (n+1)) (v : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  1 + vecMulVec (Pi.single i 1 - v) (Pi.single i 1)

def compress (i : Fin (n+1)) (v : Fin (n+1) → R)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) : Matrix (Fin n) (Fin n) R :=
  (constraintShear i v * M * (constraintShear i v)ᵀ).submatrix i.succAbove i.succAbove

theorem constraintShear_det {i : Fin (n+1)} {v : Fin (n+1) → R} (h : v i = 1) :
    (constraintShear i v).det = 1 := by
  rw [constraintShear,det_add_vecMulVec_eq_adjugate]
  simp [h]

theorem constraintShear_mulVec {i : Fin (n+1)} {v : Fin (n+1) → R} (h : v i = 1) :
    constraintShear i v *ᵥ v = Pi.single i 1 := by
  rw [constraintShear,add_mulVec,one_mulVec,vecMulVec_mulVec,single_dotProduct,h]
  simp

theorem constraintShear_map (f : R →+* S) (i : Fin (n+1)) (v : Fin (n+1) → R) :
    f.mapMatrix (constraintShear i v) = constraintShear i (f ∘ v) := by
  ext a b
  simp [constraintShear,vecMulVec_apply,Pi.single_apply,Matrix.one_apply,apply_ite f]

theorem compress_map (f : R →+* S) (i : Fin (n+1)) (v : Fin (n+1) → R)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    f.mapMatrix (compress i v M) = compress i (f ∘ v) (f.mapMatrix M) := by
  have ht : f.mapMatrix (constraintShear i v)ᵀ = (constraintShear i (f ∘ v))ᵀ := by rw [← constraintShear_map]; rfl
  unfold compress
  change (f.mapMatrix (constraintShear i v * M * (constraintShear i v)ᵀ)).submatrix i.succAbove i.succAbove = _
  rw [map_mul,map_mul,ht,constraintShear_map]

theorem compress_positive (i : Fin (n+1)) (v : Fin (n+1) → ℝ)
    {M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (h : M.PosSemidef) :
    (compress i v M).PosSemidef := by
  simpa [compress] using
    (h.mul_mul_conjTranspose_same (constraintShear i v)).submatrix i.succAbove

def rankPencil (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (v : Fin (n+1) → R) :=
  C.mapMatrix M + (X : R[X]) • vecMulVec (C ∘ v) (C ∘ v)

theorem det_constraint_change {i : Fin (n+1)} {v : Fin (n+1) → R}
    (U : Matrix (Fin (n+1)) (Fin (n+1)) R) (hdU : U.det^2 = 1)
    (hU : U *ᵥ v = Pi.single i 1) (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    ((U * M * Uᵀ).submatrix i.succAbove i.succAbove).det = (rankPencil M v).det.coeff 1 := by
  let w : Fin (n+1) → R[X] := C ∘ v
  let T := C.mapMatrix U
  let A := T * C.mapMatrix M * Tᵀ
  have hd : T.det^2 = 1 := by rw [show T = C.mapMatrix U from rfl, ← RingHom.map_det, ← map_pow, hdU, map_one]
  have ht : T *ᵥ w = Pi.single i 1 := by
    funext j
    have h := congrArg C (congrFun hU j)
    simpa [T,w,Matrix.mulVec,dotProduct,Pi.single_apply,apply_ite C] using h
  have he : T * rankPencil M v * Tᵀ =
      A + (X : R[X]) • vecMulVec (Pi.single i (1 : R[X])) (Pi.single i 1) := by
    rw [rankPencil,Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
    change A + (X : R[X]) • vecMulVec (T *ᵥ w) (T *ᵥ w) = _
    rw [ht]
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm, ← sq, hd,one_mul,
    ← smul_vecMulVec,det_add_vecMulVec_eq_adjugate,single_dotProduct,one_mul,
    Matrix.mulVec_smul, Matrix.mulVec_single_one,Pi.smul_apply,Matrix.col_apply,smul_eq_mul,
    ColumnPoly.adj_diag] at hdet
  have ha : A = C.mapMatrix (U * M * Uᵀ) := by rw [map_mul,map_mul]; rfl
  have hb : A.submatrix i.succAbove i.succAbove =
      C.mapMatrix ((U * M * Uᵀ).submatrix i.succAbove i.succAbove) := by rw [ha]; rfl
  rw [hdet,hb,ha,← RingHom.map_det,← RingHom.map_det,coeff_add,coeff_X_mul]
  simp

theorem compress_det {i : Fin (n+1)} {v : Fin (n+1) → R} (h : v i = 1)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (compress i v M).det = (rankPencil M v).det.coeff 1 := by
  exact det_constraint_change (constraintShear i v) (by rw [constraintShear_det h,one_pow])
    (constraintShear_mulVec h) M

section Linear

variable {I B : Type*} [DecidableEq I] [Fintype I] [Fintype B]

theorem linearPencil_sum (A : B → Matrix I I R) :
    linearPencil A = ∑ b, (MvPolynomial.X b : MvPolynomial B R) • (MvPolynomial.C (σ := B)).mapMatrix (A b) := by
  ext i j : 1
  simp [linearPencil,Matrix.sum_apply,mul_comm]

theorem linearPencil_compress (i : Fin (n+1)) (v : Fin (n+1) → R)
    (A : B → Matrix (Fin (n+1)) (Fin (n+1)) R) :
    linearPencil (fun b ↦ compress i v (A b)) =
      compress i (MvPolynomial.C ∘ v) (linearPencil A) := by
  rw [linearPencil_sum,linearPencil_sum]
  simp_rw [compress_map]
  ext a b : 1
  simp only [compress, Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul, Matrix.smul_mul,
    Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply]

theorem linearPencil_compress_det {i : Fin (n+1)} {v : Fin (n+1) → R} (h : v i = 1)
    (A : B → Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (linearPencil (fun b ↦ compress i v (A b))).det =
      (rankPencil (linearPencil A) (MvPolynomial.C ∘ v)).det.coeff 1 := by
  rw [linearPencil_compress, compress_det (by simp [h] : (MvPolynomial.C ∘ v) i = 1)]

end Linear

end NHBandPoisson.RevisedRing
