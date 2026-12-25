module

public import NHBandPoisson.RevisedRingTransverse

/-! The coefficient of a block diagonal pencil with transverse coordinates.
The factorials include all unforced rows and all remaining transverse columns.
The longitudinal determinant may come from a complex or a real pencil. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {I J B : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B]

def directSumForms (P : B → B → Prop) [DecidableRel P] (H : B → Matrix I I ℂ) (c : J → B)
    (b : B) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  Matrix.fromBlocks (H b) 0 0 (Complex.ofRealHom.mapMatrix (transverseForms P c b))

omit [DecidableEq B] [DecidableEq I] [Fintype I] in
theorem directSum_pencil (P : B → B → Prop) [DecidableRel P] (H : B → Matrix I I ℂ)
    (c : J → B) :
    linearPencil (directSumForms P H c) =
      Matrix.fromBlocks (linearPencil H) 0 0
        ((MvPolynomial.map Complex.ofRealHom).mapMatrix (linearPencil (transverseForms P c))) := by
  rw [map_linearPencil]
  ext i j : 1
  cases i <;> cases j <;> simp [linearPencil,directSumForms]

def factorialProduct (d : B → ℕ) : ℝ := ∏ b, ((d b).factorial : ℝ)

omit [DecidableEq B] in
theorem factorialProduct_pos (d : B → ℕ) : 0 < factorialProduct d :=
  prod_pos fun _ _ ↦ by positivity

theorem det_transverse_factor (P : B → B → Prop) [DecidableRel P] (c : J → B) :
    (linearPencil (transverseForms P c)).det =
      C (factorialProduct (rowDegree c)) * transverseFactor P (rowDegree c) := by
  ext d
  rw [transverse_coeff,coeff_C_mul,transverseFactor_coeff]
  rfl

/-- The mixed discriminant with all transverse coordinates, for either
of the two insertions in (C.6). -/
theorem directSum_moment (P : B → B → Prop) [DecidableRel P] (H : B → Matrix I I ℂ)
    (c : J → B) (r : I ⊕ J → B) {p : MvPolynomial B ℝ}
    (hH : (linearPencil H).det = MvPolynomial.map Complex.ofRealHom p) :
    determinantMoment (directSumForms P H c ∘ r) =
      Complex.ofReal (factorialProduct (rowDegree r) * factorialProduct (rowDegree c) *
        functional P (rowDegree r) (rowDegree c) (fun _ ↦ 1) p) := by
  have hdeg : Finsupp.equivFunOnFinite.symm (rowDegree r : B → ℕ) = rowDegree r :=
    Finsupp.equivFunOnFinite.symm_apply_apply _
  rw [determinantMoment_eq_coeff, directSum_pencil, Matrix.det_fromBlocks_zero₂₁,
    ← RingHom.map_det, hH, ← map_mul, coeff_map, det_transverse_factor, mul_left_comm p,
    coeff_C_mul, functional_eq_coeff, hdeg, mul_assoc]
  simp [factorialProduct]

omit [DecidableEq B] in
/-- After grouping the forced transverse coordinates by count, the
choice of the forced subset cancels the transverse factorials. -/
theorem forced_factorials (W : ℕ) (l : B → ℕ) (hl : ∀ b, l b < W) :
    (∏ b, ((W-1).choose (l b) : ℝ)) * factorialProduct (fun b ↦ W-l b-1) =
      ∏ b, (((W-1).factorial : ℝ) / ((l b).factorial : ℝ)) := by
  rw [factorialProduct,← prod_mul_distrib]
  refine prod_congr rfl fun b _ ↦ ?_
  have h := Nat.choose_mul_factorial_mul_factorial (show l b ≤ W-1 by have := hl b; omega)
  rw [eq_div_iff (by positivity),mul_right_comm,show W-l b-1 = W-1-l b by omega]
  exact_mod_cast h

end NHBandPoisson.RevisedRing
