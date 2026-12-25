module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! The finite complex unitary group and its two Gram identities. -/

@[expose] public section

open Matrix

namespace NHBandPoisson

abbrev ComplexUnitary (I : Type*) [Fintype I] [DecidableEq I] := Matrix.unitaryGroup I ℂ

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem complexUnitary_mul_conjTranspose (U : ComplexUnitary I) :
    U.val * U.valᴴ = 1 := U.property.2

theorem complexUnitary_conjTranspose_mul (U : ComplexUnitary I) :
    U.valᴴ * U.val = 1 := U.property.1

end NHBandPoisson
