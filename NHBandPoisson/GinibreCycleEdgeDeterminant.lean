module

public import NHBandPoisson.GinibreCycleFourierUnitary
public import NHBandPoisson.GinibreEdgeNormalGram
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The cycle difference multiplier contributes the factor (L^{2d}). -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

def ginibreCycleDifferenceNonconstant (l : ℕ) : Matrix (Fin l) (Fin l) ℂ :=
  Matrix.diagonal (fun j : Fin l ↦ ginibreCycleRoot (l+1)^(j.val+1)-1)

theorem ginibreUnitaryCycleFourier_diagonalizes_difference (l : ℕ) :
    (ginibreUnitaryCycleFourier l).valᴴ*
      (ginibreForwardShiftComplex (l+1)-1)*(ginibreUnitaryCycleFourier l).val =
        Matrix.diagonal (fun j : Fin (l+1) ↦ ginibreCycleRoot (l+1)^j.val-1) := by
  let U := ginibreUnitaryCycleFourier l
  let ζ := ginibreCycleRoot (l+1)
  let E := Matrix.diagonal (fun j : Fin (l+1) ↦ ζ^j.val)
  have hU : U.valᴴ*U.val=1 := Unitary.star_mul_self_of_mem U.property
  have h₁ : ginibreForwardShiftComplex (l+1)*U.val=U.val*E := by
    change ginibreForwardShiftComplex (l+1)*(_ • ginibreCycleFourierMatrix (l+1) ζ) =
      (_ • ginibreCycleFourierMatrix (l+1) ζ)*E
    rw [Matrix.mul_smul,Matrix.smul_mul,
      ginibreForwardShiftComplex_fourier (isPrimitiveRoot_ginibreCycleRoot (Nat.succ_ne_zero l))]
  have hD : E-1=Matrix.diagonal (fun j : Fin (l+1) ↦ ζ^j.val-1) := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_sub]
  change U.valᴴ*(ginibreForwardShiftComplex (l+1)-1)*U.val=_
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,h₁,Matrix.mul_sub,
    ← Matrix.mul_assoc U.valᴴ U.val E,hU,Matrix.one_mul,hD]

theorem norm_det_ginibreCycleDifferenceNonconstant (l : ℕ) :
    ‖(ginibreCycleDifferenceNonconstant l).det‖=((l+1:ℕ):ℝ) := by
  let ζ := ginibreCycleRoot (l+1)
  have hζ : IsPrimitiveRoot ζ (l+1) := isPrimitiveRoot_ginibreCycleRoot (Nat.succ_ne_zero l)
  rw [ginibreCycleDifferenceNonconstant,Matrix.det_diagonal,norm_prod]
  change (∏ j : Fin l, ‖ζ^(j.val+1)-1‖) = _
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ‖ζ^(j+1)-1‖)]
  simp_rw [norm_sub_rev]
  rw [← norm_prod,hζ.prod_one_sub_pow_eq_order]
  simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (l+1)

theorem normSq_det_ginibreCycleDifferenceNonconstant_tensor
    (l : ℕ) (J : Type*) [Fintype J] [DecidableEq J] :
    ‖(ginibreCycleDifferenceNonconstant l ⊗ₖ (1:Matrix J J ℂ)).det‖^2 =
      ((l+1:ℕ):ℝ)^(2*Fintype.card J) := by
  rw [Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one,norm_pow,
    norm_det_ginibreCycleDifferenceNonconstant,← pow_mul,mul_comm (Fintype.card J) 2]

end NHBandPoisson
