module

public import NHBandPoisson.ResidualJacobian
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Prod.Lex.Basic

/-! The determinant of the linearized ordered Schur flag constraint.
This is the algebraic Jacobian in Proposition 10.2 of arXiv:2612.04018. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators

namespace NHBandPoisson

/-- A strictly lower triangular entry, indexed first by column. -/
abbrev FlagLowerEntry (k : ℕ) := Σ j : Fin k, {i : Fin k // j < i}

/-- The coefficient of a lower entry in the lower part of the Schur commutator. -/
def schurFlagLowerDerivative {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (FlagLowerEntry k) (FlagLowerEntry k) ℂ :=
  .of fun p q ↦
    (if q.1 = p.1 then A p.2.val q.2.val else 0) -
    (if q.2.val = p.2.val then A q.1 p.1 else 0)

private def flagLowerOrderKey {k : ℕ} (p : FlagLowerEntry k) : ℕ ×ₗ Fin k :=
  toLex (p.2.val.val - p.1.val, p.1)

private theorem flagLowerOrderKey_injective (k : ℕ) :
    Function.Injective (flagLowerOrderKey (k := k)) := by
  rintro ⟨j,i,hi⟩ ⟨l,r,hr⟩ h
  have h' := toLex.injective h
  have hcol := congrArg Prod.snd h'
  change j = l at hcol
  subst l
  have hgrade := congrArg Prod.fst h'
  change i.val - j.val = r.val - j.val at hgrade
  have hi' : j.val < i.val := hi
  have hr' : j.val < r.val := hr
  have : i = r := Fin.ext (by omega)
  subst r
  rfl

theorem schurFlagLowerDerivative_det {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) :
    (schurFlagLowerDerivative A).det = (vandermonde fun i ↦ A i i).det := by
  let _ : LinearOrder (FlagLowerEntry k) :=
    LinearOrder.lift' flagLowerOrderKey (flagLowerOrderKey_injective k)
  have hUpper : (schurFlagLowerDerivative A).IsUpperTriangular := by
    rintro ⟨j,i,hi⟩ ⟨l,r,hr⟩ h
    change flagLowerOrderKey (⟨l,r,hr⟩ : FlagLowerEntry k) <
      flagLowerOrderKey (⟨j,i,hi⟩ : FlagLowerEntry k) at h
    rw [flagLowerOrderKey,flagLowerOrderKey,Prod.Lex.toLex_lt_toLex] at h
    have hi' : j.val < i.val := hi
    have hr' : l.val < r.val := hr
    change (if l = j then A i r else 0) - (if r = i then A l j else 0) = 0
    have h₁ : (if l = j then A i r else 0) = 0 := by
      split
      next hl =>
        subst l
        apply hA
        change r.val < i.val
        rcases h with h | ⟨_,hlt⟩
        · change r.val-j.val < i.val-j.val at h
          omega
        · exact (lt_irrefl _ hlt).elim
      next => rfl
    have h₂ : (if r = i then A l j else 0) = 0 := by
      split
      next he =>
        subst r
        apply hA
        change j.val < l.val
        rcases h with h | ⟨he,hlt⟩
        · change i.val-l.val < i.val-j.val at h
          omega
        · change i.val-l.val = i.val-j.val at he
          have hlt' : l.val < j.val := hlt
          omega
      next => rfl
    rw [h₁,h₂,sub_zero]
  rw [det_of_isUpperTriangular hUpper,det_vandermonde,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  have hDiag (i : {i : Fin k // j < i}) :
      schurFlagLowerDerivative A ⟨j,i⟩ ⟨j,i⟩ = A i i - A j j := by
    simp [schurFlagLowerDerivative]
  simp_rw [hDiag]
  exact (Finset.prod_subtype (Finset.Ioi j) (fun _ ↦ Finset.mem_Ioi) (fun i ↦ A i i - A j j)).symm

/-- The coefficient of a complementary entry in `D * Y - Y * A`. -/
def schurFlagComplementDerivative {k m : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
  .of fun p q ↦
    (if q.1 = p.1 then D p.2 q.2 else 0) -
    (if q.2 = p.2 then A q.1 p.1 else 0)

theorem schurFlagComplementDerivative_det {k m : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsUpperTriangular) :
    (schurFlagComplementDerivative A D).det =
      ∏ j : Fin k, (D - A j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det := by
  classical
  let b (p : Fin k × Fin m) : (Fin k)ᵒᵈ := OrderDual.toDual p.1
  have hTri : (schurFlagComplementDerivative A D).BlockTriangular b := by
    intro p q hpq
    change p.1 < q.1 at hpq
    change (if q.1 = p.1 then D p.2 q.2 else 0) -
      (if q.2 = p.2 then A q.1 p.1 else 0) = 0
    simp [hpq.ne',hA hpq]
  rw [hTri.det_fintype]
  apply Finset.prod_congr rfl
  intro j _
  let e : Fin m ≃ {p : Fin k × Fin m // b p = j} :=
    { toFun := fun i ↦ ⟨(OrderDual.ofDual j,i),rfl⟩
      invFun := fun p ↦ p.val.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext p.property.symm rfl) }
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext i l
  change ((if OrderDual.ofDual j = OrderDual.ofDual j then D i l else 0) -
    (if l = i then A j j else 0)) =
    (D - A j j • (1 : Matrix (Fin m) (Fin m) ℂ)) i l
  by_cases h : i = l <;> simp [h,Ne.symm]

/-- The full linearized constraint in complementary, lower and upper coordinates
has these diagonal blocks. The off-diagonal blocks couple the three equations. -/
def schurFlagDerivative {k m : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    {U : Type*} [DecidableEq U] (B : Matrix (FlagLowerEntry k) (Fin k × Fin m) ℂ)
    (C : Matrix U ((FlagLowerEntry k) ⊕ (Fin k × Fin m)) ℂ) :
    Matrix (((FlagLowerEntry k) ⊕ (Fin k × Fin m)) ⊕ U)
      (((FlagLowerEntry k) ⊕ (Fin k × Fin m)) ⊕ U) ℂ :=
  fromBlocks (fromBlocks (schurFlagLowerDerivative A) B 0 (schurFlagComplementDerivative A D))
    0 C (-1)

theorem schurFlagDerivative_abs_det_restrictScalars {k m : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsUpperTriangular) {U : Type*} [Fintype U] [DecidableEq U]
    (B : Matrix (FlagLowerEntry k) (Fin k × Fin m) ℂ)
    (C : Matrix U ((FlagLowerEntry k) ⊕ (Fin k × Fin m)) ℂ) :
    |LinearMap.det ((schurFlagDerivative A D B C).toLin'.restrictScalars ℝ)| =
      ‖(vandermonde fun i ↦ A i i).det‖^2 *
        ∏ j : Fin k, ‖(D - A j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖^2 := by
  rw [LinearMap.det_restrictScalars,LinearMap.det_toLin',Algebra.norm_complex_eq]
  change |Complex.normSq (schurFlagDerivative A D B C).det| = _
  rw [abs_of_nonneg (Complex.normSq_nonneg _),schurFlagDerivative,det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁,schurFlagLowerDerivative_det A hA,schurFlagComplementDerivative_det A D hA,
    Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_eq_norm_sq, Finset.prod_pow, Matrix.det_neg]

end NHBandPoisson
