module

public import NHBandPoisson.HermitianConeMeasure
public import NHBandPoisson.UnitaryRowFrameExtension
public import NHBandPoisson.SchurFlagRowEnergy

/-! A full-rank block of the flag can be rotated so that its Gram square root lies in the selected coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}

/-- The orthonormal part of a block column frame can be sent to any fixed coordinate frame. -/
theorem exists_schurFlagBlockRotation
    (e : Fin k ↪ R) (X : Matrix R (Fin k) ℂ) (hX : (Xᴴ*X).PosDef) :
    ∃ U : ComplexUnitary R, ∃ T : Matrix (Fin k) (Fin k) ℂ,
      T.PosDef ∧ T*T = Xᴴ*X ∧ U.val*X = (flagActiveRows e)ᴴ*T := by
  obtain ⟨T,hT,hTT⟩ := exists_posDef_squareRoot hX
  let V := X*T⁻¹
  have hInv : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit
  have hV : Vᴴ*V = 1 := by
    unfold V
    rw [Matrix.conjTranspose_mul,hT.isHermitian.inv.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc T⁻¹ Xᴴ X,← hTT,← Matrix.mul_assoc T⁻¹ T T,
      Matrix.nonsing_inv_mul _ hInv,Matrix.one_mul,Matrix.mul_nonsing_inv _ hInv]
  obtain ⟨U,hU⟩ := exists_unitaryRowFrame_eq e Vᴴ
    (by rw [Matrix.conjTranspose_conjTranspose,hV])
  have hRow : flagActiveRows e * U.val = Vᴴ := by
    rw [flagActiveRows_mul]
    exact hU
  have hCol : U.valᴴ * (flagActiveRows e)ᴴ = V := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hRow
  have hUV : U.val*V = (flagActiveRows e)ᴴ := by
    rw [← hCol,← Matrix.mul_assoc,complexUnitary_mul_conjTranspose U,Matrix.one_mul]
  refine ⟨U,T,hT,hTT,?_⟩
  have hXT : V*T = X := by
    unfold V
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hInv,Matrix.mul_one]
  conv_lhs => arg 2; rw [← hXT]
  rw [← Matrix.mul_assoc,hUV]

end NHBandPoisson
