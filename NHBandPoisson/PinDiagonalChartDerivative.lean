module

public import NHBandPoisson.PinDiagonalDeterminant
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The one-complex-variable spectral chart and its inverse-square Jacobian. -/

@[expose] public section

open MeasureTheory
open scoped Matrix Polynomial

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The characteristic polynomial is affine in a diagonal increment,
with coefficient the negative of the principal minor polynomial. -/
theorem charpoly_addPinDiagonal (A : BandMatrix W ℓ) (i : Site W ℓ) (d : ℂ) :
    (addPinDiagonal A i d).charpoly = A.charpoly - Polynomial.C d * (principalMinor A i).charpoly := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Matrix.eval_charpoly]
  let M := Matrix.scalar (Site W ℓ) z - A
  have hM : Matrix.scalar (Site W ℓ) z - addPinDiagonal A i d =
      M.updateCol i (M.col i + (-d) • Pi.single i 1) := by
    ext j k
    by_cases hk : k = i
    · subst k
      by_cases hj : j = i
      · subst j
        simp [M, addPinDiagonal, Matrix.col_apply]
        ring
      · simp [M, addPinDiagonal, Matrix.col_apply, Matrix.single_apply_of_row_ne (Ne.symm hj),
          Pi.single_eq_of_ne hj]
    · simp [M, addPinDiagonal, Matrix.single_apply_of_col_ne i j (Ne.symm hk), hk]
  have hB : principalMinor M i = Matrix.scalar (DeletedSite i) z - principalMinor A i := by
    ext j k
    have h : j.val = k.val ↔ j = k := Subtype.val_injective.eq_iff
    simp [M, principalMinor, Matrix.scalar_apply, Matrix.diagonal_apply, h]
  rw [hM, Matrix.det_updateCol_add,
    show M.updateCol i (M.col i) = M from Matrix.updateCol_eq_self M i, Matrix.det_updateCol_smul,
    det_updateCol_pin_basis, one_mul, hB]
  simp [M, sub_eq_add_neg, neg_mul]

/-- The diagonal increment read from the quotient of characteristic polynomials. -/
noncomputable def pinSpectralParameter (A : BandMatrix W ℓ) (i : Site W ℓ) (z : ℂ) : ℂ :=
  A.charpoly.eval z / (principalMinor A i).charpoly.eval z

theorem measurable_pinSpectralParameter (A : BandMatrix W ℓ) (i : Site W ℓ) :
    Measurable (pinSpectralParameter A i) :=
  A.charpoly.continuous.measurable.div (principalMinor A i).charpoly.continuous.measurable

theorem isRoot_addPinDiagonal_iff_eq_parameter (A : BandMatrix W ℓ) (i : Site W ℓ) (z d : ℂ)
    (h : (principalMinor A i).charpoly.eval z ≠ 0) :
    (addPinDiagonal A i d).charpoly.IsRoot z ↔ d = pinSpectralParameter A i z := by
  change (addPinDiagonal A i d).charpoly.eval z = 0 ↔ _
  rw [charpoly_addPinDiagonal, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    sub_eq_zero, pinSpectralParameter, eq_div_iff h, eq_comm]

/-- At a simple eigenvalue the chart derivative is the reciprocal of the
diagonal spectral projector residue. -/
theorem hasDerivAt_pinSpectralParameter (A : BandMatrix W ℓ) (i : Site W ℓ) {z d : ℂ}
    (h : (principalMinor A i).charpoly.eval z ≠ 0) (hroot : (addPinDiagonal A i d).charpoly.IsRoot z) :
    HasDerivAt (pinSpectralParameter A i)
      ((addPinDiagonal A i d).charpoly.derivative.eval z / (principalMinor A i).charpoly.eval z) z := by
  let P := A.charpoly
  let Q := (principalMinor A i).charpoly
  have he : P.eval z = d * Q.eval z := by
    have hs := (isRoot_addPinDiagonal_iff_eq_parameter A i z d h).mp hroot
    exact ((eq_div_iff h).mp hs).symm
  have hd : HasDerivAt (pinSpectralParameter A i)
      ((P.derivative.eval z * Q.eval z - P.eval z * Q.derivative.eval z) / Q.eval z ^ 2) z :=
    (P.hasDerivAt z).div (Q.hasDerivAt z) h
  convert hd using 1
  rw [charpoly_addPinDiagonal, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  change (P.derivative.eval z - d * Q.derivative.eval z) / Q.eval z =
    (P.derivative.eval z * Q.eval z - P.eval z * Q.derivative.eval z) / (Q.eval z) ^ 2
  rw [he]
  field_simp [h]

theorem principalMinor_addPinDiagonal (A : BandMatrix W ℓ) (i : Site W ℓ) (d : ℂ) :
    principalMinor (addPinDiagonal A i d) i = principalMinor A i := by
  ext j k
  simp [principalMinor, addPinDiagonal, Matrix.single_apply_of_row_ne j.property.symm]

/-- Squared modulus of the diagonal cofactor ratio at an eigenvalue. -/
noncomputable def pinDiagonalResidueWeight (A : BandMatrix W ℓ) (i : Site W ℓ) (z : ℂ) : ℝ :=
  ‖(principalMinor A i).charpoly.eval z / A.charpoly.derivative.eval z‖ ^ 2

theorem pinDiagonalResidueWeight_mul_norm_deriv_sq (A : BandMatrix W ℓ) (i : Site W ℓ) {z d : ℂ}
    (h : (principalMinor A i).charpoly.eval z ≠ 0) (hroot : (addPinDiagonal A i d).charpoly.IsRoot z)
    (hderiv : (addPinDiagonal A i d).charpoly.derivative.eval z ≠ 0) :
    pinDiagonalResidueWeight (addPinDiagonal A i d) i z * ‖deriv (pinSpectralParameter A i) z‖ ^ 2 = 1 := by
  rw [pinDiagonalResidueWeight, principalMinor_addPinDiagonal, (hasDerivAt_pinSpectralParameter A i h hroot).deriv,
    ← mul_pow, ← norm_mul]
  have he : ((principalMinor A i).charpoly.eval z / (addPinDiagonal A i d).charpoly.derivative.eval z) *
      ((addPinDiagonal A i d).charpoly.derivative.eval z / (principalMinor A i).charpoly.eval z) = 1 := by
    field_simp [h,hderiv]
  rw [he, norm_one, one_pow]

end NHBandPoisson
