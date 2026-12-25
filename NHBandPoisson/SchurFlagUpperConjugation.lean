module

public import NHBandPoisson.SchurFlagChartDirections
public import NHBandPoisson.OrderedSchurBasis
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! The determinant of conjugation on the strictly upper Schur entries.
This is the change of variables from an affine flag basis to its
orthonormal basis. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {k : ℕ}

/-- In this formula the strictly upper entry is indexed by its row
followed by its strictly larger column. -/
def schurFlagStrictUpperInsert (k : ℕ) : (FlagLowerEntry k → ℂ) →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
  flagMatrixInsert Sigma.fst (fun p ↦ p.2.val)

def schurFlagStrictUpperReadout (k : ℕ) : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (FlagLowerEntry k → ℂ) where
  toFun A p := A p.1 p.2.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def schurFlagUpperConjugationMap (U V : Matrix (Fin k) (Fin k) ℂ) :
    (FlagLowerEntry k → ℂ) →ₗ[ℂ] (FlagLowerEntry k → ℂ) :=
  (schurFlagStrictUpperReadout k).comp
    ((mulRightLinearMap (Fin k) ℂ V).comp
      ((mulLeftLinearMap (Fin k) ℂ U).comp (schurFlagStrictUpperInsert k)))

def schurFlagUpperConjugationMatrix (U V : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (FlagLowerEntry k) (FlagLowerEntry k) ℂ :=
  .of fun p q ↦ U p.1 q.1 * V q.2.val p.2.val

theorem toMatrix_schurFlagUpperConjugationMap (U V : Matrix (Fin k) (Fin k) ℂ) :
    LinearMap.toMatrix' (schurFlagUpperConjugationMap U V) = schurFlagUpperConjugationMatrix U V := by
  ext p q
  rw [LinearMap.toMatrix'_apply]
  change (U * (schurFlagStrictUpperInsert k (Pi.single q 1)) * V) p.1 p.2.val =
    U p.1 q.1 * V q.2.val p.2.val
  rw [schurFlagStrictUpperInsert,flagMatrixInsert_single]
  rw [Matrix.mul_assoc]
  rw [Matrix.mul_apply,Finset.sum_eq_single q.1]
  · rw [Matrix.single_mul_apply_same,one_mul]
  · intro r _ hr
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hr, mul_zero]
  · simp

private def strictUpperConjugationOrder (p : FlagLowerEntry k) : ℕ ×ₗ Fin k :=
  toLex (p.2.val.val - p.1.val,p.1)

private theorem strictUpperConjugationOrder_injective (k : ℕ) :
    Function.Injective (strictUpperConjugationOrder (k := k)) := by
  rintro ⟨i,j,hij⟩ ⟨r,s,hrs⟩ h
  have hp := toLex.injective h
  have hi : i = r := congrArg Prod.snd hp
  subst r
  have hGap : j.val-i.val = s.val-i.val := congrArg Prod.fst hp
  have hj : i.val < j.val := hij
  have hs : i.val < s.val := hrs
  have hjs : j = s := Fin.ext (by omega)
  subst s
  rfl

theorem det_schurFlagUpperConjugationMap
    (U V : Matrix (Fin k) (Fin k) ℂ) (hU : U.IsUpperTriangular) (hV : V.IsUpperTriangular) :
    LinearMap.det (schurFlagUpperConjugationMap U V) =
      ∏ p : FlagLowerEntry k, U p.1 p.1 * V p.2.val p.2.val := by
  let _ : LinearOrder (FlagLowerEntry k) :=
    LinearOrder.lift' strictUpperConjugationOrder (strictUpperConjugationOrder_injective k)
  have hTri : (schurFlagUpperConjugationMatrix U V)ᵀ.IsUpperTriangular := by
    intro p q hpq
    change strictUpperConjugationOrder q < strictUpperConjugationOrder p at hpq
    have hp : p.1.val < p.2.val.val := p.2.property
    have hq : q.1.val < q.2.val.val := q.2.property
    change U q.1 p.1 * V p.2.val q.2.val = 0
    by_cases h₁ : q.1 ≤ p.1
    · by_cases h₂ : p.2.val ≤ q.2.val
      · rw [strictUpperConjugationOrder,strictUpperConjugationOrder,Prod.Lex.toLex_lt_toLex] at hpq
        have h₁' : q.1.val ≤ p.1.val := h₁
        have h₂' : p.2.val.val ≤ q.2.val.val := h₂
        rcases hpq with hg | ⟨he,hlt⟩
        · change q.2.val.val - q.1.val < p.2.val.val - p.1.val at hg
          omega
        · change q.2.val.val - q.1.val = p.2.val.val - p.1.val at he
          have hlt' : q.1.val < p.1.val := hlt
          omega
      · rw [hV (lt_of_not_ge h₂),mul_zero]
    · rw [hU (lt_of_not_ge h₁),zero_mul]
  rw [← LinearMap.det_toMatrix',toMatrix_schurFlagUpperConjugationMap,
    ← Matrix.det_transpose (schurFlagUpperConjugationMatrix U V),
    Matrix.det_of_isUpperTriangular hTri]
  rfl

theorem abs_det_schurFlagUpperConjugationMap (U : Matrix (Fin k) (Fin k) ℂ)
    (hU : U.IsUpperTriangular) (hdet : U.det ≠ 0) :
    |LinearMap.det ((schurFlagUpperConjugationMap U U⁻¹).restrictScalars ℝ)| =
      ∏ p : FlagLowerEntry k, (‖U p.1 p.1‖ / ‖U p.2.val p.2.val‖) ^ 2 := by
  let V := U⁻¹
  have hV : V.IsUpperTriangular := upperTriangular_nonsing_inv U hU
  have hd (i : Fin k) : V i i = (U i i)⁻¹ := by
    have h := upperTriangular_mul_apply_diag U V hU hV i
    change (U * U⁻¹) i i = U i i * V i i at h
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_apply_eq] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)
  rw [LinearMap.det_restrictScalars,det_schurFlagUpperConjugationMap U V hU hV,
    Algebra.norm_complex_eq]
  change |Complex.normSq (∏ p : FlagLowerEntry k, U p.1 p.1 * V p.2.val p.2.val)| = _
  rw [abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,norm_prod,Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl (fun p _ ↦ by rw [norm_mul,hd,norm_inv,div_eq_mul_inv])

end NHBandPoisson
