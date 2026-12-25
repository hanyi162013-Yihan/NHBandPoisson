module

public import NHBandPoisson.SchurFlagAdjugateRightProfile

/-! The selected spectral mark in a Schur fibre is its right flag
profile whenever the corresponding complementary determinant is nonzero. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ
local notation "A" => Matrix R R ℂ

theorem adjugateRightBlockMassProfile_eq_schurFlagProfile
    (d : R ≃ Site W L) (X₀ : A) (u : U) (z : Z) (v : P) (j : Fin k)
    (hz : Function.Injective z)
    (hFrame : X₀ * schurFlagUnitaryColumns u = schurFlagUnitaryColumns u * schurFlagUpperOfSpectral z v)
    (hComp : ((schurFlagComplementColumns u)ᴴ * X₀ * schurFlagComplementColumns u -
      z j • (1 : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0) :
    adjugateRightBlockMassProfile (X₀.submatrix d.symm d.symm) (z j) =
      schurFlagRightBlockMassProfile d u z v j := by
  let X := X₀.submatrix d.symm d.symm
  have hMult : X.charpoly.rootMultiplicity (z j) = 1 := by
    rw [show X.charpoly = X₀.charpoly from Matrix.charpoly_reindex d X₀]
    exact rootMultiplicity_schurFlag_selected_eq_one X₀ u z v j hz hFrame hComp
  have hRoot : X.charpoly.IsRoot (z j) := (Polynomial.rootMultiplicity_pos X.charpoly_monic.ne_zero).mp
    (by rw [hMult]; exact Nat.one_pos)
  let e := schurFlagLiftedEigenvector u z v j
  let p (i : Site W L) := e (d.symm i)
  have he : e ≠ 0 := schurFlagLiftedEigenvector_ne_zero u z v hz j
  have hp : p ≠ 0 := by
    intro h
    apply he
    funext r
    simpa only [p, d.symm_apply_apply, Pi.zero_apply] using congrFun h (d r)
  have hEig : X₀ *ᵥ e = z j • e := by
    unfold e schurFlagLiftedEigenvector
    rw [Matrix.mulVec_mulVec, hFrame, ← Matrix.mulVec_mulVec,
      schurFlagUpperOfSpectral_mulVec_triangularEigenvector, Matrix.mulVec_smul]
  have hEig' : RightEigenpair X (z j) p := by
    funext i
    have hi := congrFun hEig (d.symm i)
    let f (q : Site W L) := X₀ (d.symm i) (d.symm q) * p q
    have hsum : (∑ r : R, X₀ (d.symm i) r * e r) = ∑ q : Site W L, f q := by
      simpa only [f, p, d.symm_apply_apply] using d.sum_comp f
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hsum] at hi
    exact hi
  have hMass : totalMass p = ∑ r : R, ‖e r‖ ^ 2 := by
    unfold totalMass blockMass
    calc
      _ = ∑ i : Site W L, ‖p i‖ ^ 2 := (Fintype.sum_prod_type (f := fun i : Site W L => ‖p i‖ ^ 2)).symm
      _ = _ := d.symm.sum_comp (fun r => ‖e r‖ ^ 2)
  funext i
  rw [adjugateRightBlockMassProfile_eq_of_simple_eigenvector X (z j) hRoot hMult.le p hp hEig' i, hMass]
  rfl

end NHBandPoisson
