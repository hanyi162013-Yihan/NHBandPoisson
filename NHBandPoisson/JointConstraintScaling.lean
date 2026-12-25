module

public import NHBandPoisson.JointFullConstraintGram

/-! The change from coordinate-pinned lines to unit lines has the
same mass factors as the two Gaussian projective densities. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

def jointTrimmedConstraintScale (a b : ℂ) : Matrix (Fin (n+1) ⊕ Fin n) (Fin (n+1) ⊕ Fin n) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ ↦ b) (fun _ ↦ a))

theorem jointTrimmedConstraintMatrix_smul (S : Fin (n+1) → Fin (n+1) → Prop)
    (l r : Fin (n+1) → ℂ) (a b : ℂ) :
    jointTrimmedConstraintMatrix S (a • l) (b • r) =
      jointTrimmedConstraintScale (n:=n) a b*jointTrimmedConstraintMatrix S l r := by
  ext i p
  rw [jointTrimmedConstraintScale,Matrix.diagonal_mul]
  rcases i with i | i <;>
    simp only [jointTrimmedConstraintMatrix,Matrix.submatrix_apply,jointTrimmedConstraintIndex,
      Sum.map_inl,Sum.map_inr,id_eq,jointFullConstraintMatrix,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
      Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero]

theorem norm_det_jointTrimmedConstraintScale_sq (a b : ℂ) :
    ‖(jointTrimmedConstraintScale (n:=n) a b).det‖^2=
      (‖b‖^2)^(n+1)*(‖a‖^2)^n := by
  unfold jointTrimmedConstraintScale
  rw [Matrix.det_diagonal,Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    norm_mul,mul_pow,norm_pow]
  rw [← pow_mul,← pow_mul, Nat.mul_comm (n+1) 2,Nat.mul_comm n 2,pow_mul,pow_mul]

theorem det_jointTrimmedConstraintGram_smul (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (l r : Fin (n+1) → ℂ) (a b : ℂ) :
    (jointTrimmedConstraintMatrix S (a • l) (b • r)*
      (jointTrimmedConstraintMatrix S (a • l) (b • r))ᴴ).det=
      (((‖b‖^2)^(n+1)*(‖a‖^2)^n:ℝ):ℂ)*
        (jointTrimmedConstraintMatrix S l r*(jointTrimmedConstraintMatrix S l r)ᴴ).det := by
  rw [jointTrimmedConstraintMatrix_smul,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (jointTrimmedConstraintMatrix S l r),Matrix.det_mul,Matrix.det_mul,
    Matrix.det_conjTranspose,← norm_det_jointTrimmedConstraintScale_sq]
  rw [mul_right_comm,Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]

end NHBandPoisson
