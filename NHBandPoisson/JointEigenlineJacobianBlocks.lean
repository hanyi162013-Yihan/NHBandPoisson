module

public import NHBandPoisson.KernelProjectionCofactors

/-! The two complex diagonal Jacobian blocks for the simultaneous
right and left eigenline constraints. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def jointRightConstraintBlock (Y U : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.of fun i j ↦ j.elim (fun a ↦ (Y*U) i (.inl a)) (fun _ ↦ -U i (.inr ()))

def jointReducedMatrix (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) : Matrix ι ι ℂ :=
  (Vᴴ*Y*U).submatrix Sum.inl Sum.inl

def jointFrameOverlap (U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) : ℂ :=
  (Vᴴ*U) (.inr ()) (.inr ())

theorem left_rotate_jointRightConstraintBlock_eq (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (hLeft : ∀ j : ι, (Vᴴ*Y*U) (.inr ()) (.inl j)=0) :
    Vᴴ*jointRightConstraintBlock Y U=
      Matrix.fromBlocks (jointReducedMatrix Y U V)
        (-(Vᴴ*U).submatrix Sum.inl Sum.inr) 0
        (-(Vᴴ*U).submatrix Sum.inr Sum.inr) := by
  ext i j
  cases j with
  | inl j =>
    have h (i : ι ⊕ Unit) : (Vᴴ*jointRightConstraintBlock Y U) i (.inl j)=(Vᴴ*Y*U) i (.inl j) := by
      rw [Matrix.mul_assoc]
      rfl
    rw [h]
    cases i with
    | inl i => rfl
    | inr i => cases i; exact hLeft j
  | inr j =>
    cases j
    have h (i : ι ⊕ Unit) :
        (Vᴴ*jointRightConstraintBlock Y U) i (.inr ())=-(Vᴴ*U) i (.inr ()) := by
      simp only [Matrix.mul_apply,jointRightConstraintBlock,Matrix.of_apply,Sum.elim_inr,
        mul_neg,Finset.sum_neg_distrib]
    rw [h]
    cases i <;> rfl

theorem norm_det_jointRightConstraintBlock (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (hV : Vᴴ*V=1) (hLeft : ∀ j : ι, (Vᴴ*Y*U) (.inr ()) (.inl j)=0) :
    ‖(jointRightConstraintBlock Y U).det‖=
      ‖jointFrameOverlap U V‖*‖(jointReducedMatrix Y U V).det‖ := by
  have hUnit : Vᴴ*(Vᴴ)ᴴ=1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hV
  have hW := congrArg (fun A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ ↦ ‖A.det‖)
    (left_rotate_jointRightConstraintBlock_eq Y U V hLeft)
  simp only [Matrix.det_mul,norm_mul,norm_det_eq_one_of_mul_conjTranspose Vᴴ hUnit,one_mul,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique,Matrix.neg_apply,Matrix.submatrix_apply,
    norm_neg,jointFrameOverlap] at hW
  exact hW.trans (mul_comm _ _)

theorem jointEigenlineDiagonalJacobian_sq (Y U V : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
    (hV : Vᴴ*V=1) (hLeft : ∀ j : ι, (Vᴴ*Y*U) (.inr ()) (.inl j)=0) :
    ‖(jointRightConstraintBlock Y U).det‖^2*‖((jointReducedMatrix Y U V)ᴴ).det‖^2=
      ‖jointFrameOverlap U V‖^2*‖(jointReducedMatrix Y U V).det‖^4 := by
  rw [norm_det_jointRightConstraintBlock Y U V hV hLeft,Matrix.det_conjTranspose,
    norm_star]
  ring

end NHBandPoisson
