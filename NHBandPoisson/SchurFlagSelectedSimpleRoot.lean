module

public import NHBandPoisson.SchurFlagComplementBasis
public import NHBandPoisson.SchurFlagSpatialEigenprofiles
public import NHBandPoisson.ResidueProjector

/-! A selected eigenvalue in an ordered Schur chart is simple as soon
as the complementary determinant at that eigenvalue is nonzero. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators Polynomial

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "A" => Matrix R R ℂ
local notation "M" => Matrix (Fin m) (Fin m) ℂ
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ

theorem rootMultiplicity_schurFlag_selected_eq_one
    (X₀ : A) (u : U) (z : Z) (v : P) (j : Fin k) (hz : Function.Injective z)
    (hFrame : X₀ * schurFlagUnitaryColumns u = schurFlagUnitaryColumns u * schurFlagUpperOfSpectral z v)
    (hComp : ((schurFlagComplementColumns u)ᴴ * X₀ * schurFlagComplementColumns u - z j • (1 : M)).det ≠ 0) :
    X₀.charpoly.rootMultiplicity (z j) = 1 := by
  let B := schurFlagUpperOfSpectral z v
  let C := (schurFlagComplementColumns u)ᴴ * X₀ * schurFlagComplementColumns u
  have hU : IsUnit u.val.det := Matrix.isUnit_det_of_left_inverse (complexUnitary_conjTranspose_mul u)
  have hAdapt := charpoly_schurFlagAdaptedBlocks u.val X₀ B hU hFrame
  rw [Matrix.inv_eq_left_inv (complexUnitary_conjTranspose_mul u), schurFlagComplementColumns_compress] at hAdapt
  let p (i : Fin k) : ℂ[X] := Polynomial.X - Polynomial.C (z i)
  have hB : B.charpoly = ∏ i : Fin k, p i := by
    rw [Matrix.charpoly_of_isUpperTriangular _ (schurFlagUpperOfSpectral_isUpperTriangular z v)]
    simp only [p, schurFlagUpperOfSpectral_diag]
  let q := ∏ i ∈ (Finset.univ : Finset (Fin k)).erase j, p i
  have hQ : (∏ i : Fin k, p i) = p j * q :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hQ₀ : q.eval (z j) ≠ 0 := by
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simp only [p, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (fun hij => (Finset.ne_of_mem_erase hi) (hz hij).symm)
  have hC₀ : C.charpoly.eval (z j) ≠ 0 := by
    rw [eval_charpoly_eq_det_smul_sub, ← neg_sub, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hComp
  have hQ_C : (q * C.charpoly).eval (z j) ≠ 0 := by
    rw [Polynomial.eval_mul]
    exact mul_ne_zero hQ₀ hC₀
  have hNZ : p j * (q * C.charpoly) ≠ 0 := by
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (fun he => hQ_C (by simp [he]))
  rw [hAdapt, hB, hQ, mul_assoc, Polynomial.rootMultiplicity_mul hNZ,
    Polynomial.rootMultiplicity_eq_zero hQ_C, add_zero]
  exact Polynomial.rootMultiplicity_X_sub_C_self

end NHBandPoisson
