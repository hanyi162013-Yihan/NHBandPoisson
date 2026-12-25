module

public import NHBandPoisson.SchurFlagSpatialEigenprofiles
public import NHBandPoisson.SchurFlagOrthonormalFrame

/-! A right block-mass profile is a function of the Gram field and the
eigenvector in the ordered Schur flag. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

private theorem sum_norm_sq_eq_star_dotProduct_re {I : Type*} [Fintype I] (v : I → ℂ) :
    ∑ i, ‖v i‖ ^ 2 = (star v ⬝ᵥ v).re := by
  change (∑ i, ‖v i‖ ^ 2) = Complex.reCLM (∑ i, star (v i) * v i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖v i‖ ^ 2 = (conj (v i) * v i).re
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem sum_norm_sq_mulVec_eq_gram {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (v : J → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  rw [sum_norm_sq_eq_star_dotProduct_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ

theorem schurFlagRightBlockMassProfile_eq_gram_quadratic
    (d : R ≃ Site W L) (u : U) (z : Z) (v : P) (j : Fin k) (i : Fin L) :
    let e := schurFlagTriangularEigenvector z v j
    let F₀ := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    schurFlagRightBlockMassProfile d u z v j i =
      (L : ℝ) * (star e ⬝ᵥ (F₀ *ᵥ e)).re / ∑ p : Fin k, ‖e p‖ ^ 2 := by
  intro e F₀
  let Q := schurFlagUnitaryColumns u
  let P₀ := flagActiveRows (schurFlagRingBlockEmbedding d i)
  have hRow (a : Fin W) : (schurFlagLiftedEigenvector u z v j) (d.symm (i, a)) = ((P₀ * Q) *ᵥ e) a := by
    unfold P₀
    rw [flagActiveRows_mul]
    rfl
  have hF : (P₀ * Q)ᴴ * (P₀ * Q) = F₀ := by
    unfold F₀ schurFlagRingBlockMass flagConstraintCovariance
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, P₀, Q]
  have hMass : (∑ a : Fin W, ‖schurFlagLiftedEigenvector u z v j (d.symm (i, a))‖ ^ 2) =
      (star e ⬝ᵥ (F₀ *ᵥ e)).re := by
    simp only [hRow]
    rw [sum_norm_sq_mulVec_eq_gram, hF]
  have hTotal : (∑ p : R, ‖schurFlagLiftedEigenvector u z v j p‖ ^ 2) = ∑ p : Fin k, ‖e p‖ ^ 2 := by
    change (∑ p : R, ‖(Q *ᵥ e) p‖ ^ 2) = _
    rw [sum_norm_sq_mulVec_eq_gram, show Qᴴ * Q = 1 from schurFlagUnitaryColumns_gram u,
      Matrix.one_mulVec, ← sum_norm_sq_eq_star_dotProduct_re]
  dsimp only [schurFlagRightBlockMassProfile]
  rw [hMass, hTotal]

end NHBandPoisson
