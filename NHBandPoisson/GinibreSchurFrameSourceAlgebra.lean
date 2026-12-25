module

public import NHBandPoisson.GinibreDeterminantTraceBound
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The scalar source separates from the microscopic quadratic cost.
The mixed correction is an ordered cyclic summation by parts. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "M" => Matrix I I ℂ

def ginibreSchurFramePairing (F S : J → M) (A B : M) : ℂ :=
  ∑ i, (Aᴴ*F i*B*(S i)⁻¹).trace

def ginibreSchurFrameCost (F S : J → M) (A : M) : ℝ :=
  (ginibreSchurFramePairing F S A A).re

theorem ginibreSchurFramePairing_adjoint (F S : J → M) (A B : M)
    (hF : ∀ i, (F i).IsHermitian) (hS : ∀ i, (S i).IsHermitian) :
    star (ginibreSchurFramePairing F S A B) = ginibreSchurFramePairing F S B A := by
  unfold ginibreSchurFramePairing
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,(hF i).eq,(hS i).inv.eq,
    Matrix.trace_mul_comm ((S i)⁻¹)]
  simp only [Matrix.mul_assoc]

theorem ginibreSchurFrameCost_add_scalar (F S : J → M) (A : M) (a : ℂ)
    (hF : ∀ i, (F i).IsHermitian) (hS : ∀ i, (S i).IsHermitian) :
    ginibreSchurFrameCost F S (a • (1:M)+A) =
      ‖a‖^2*ginibreSchurFrameCost F S 1+ginibreSchurFrameCost F S A+
        2*(a*ginibreSchurFramePairing F S A 1).re := by
  have h := ginibreSchurFramePairing_adjoint F S A 1 hF hS
  have hPair :
      ginibreSchurFramePairing F S (a • (1:M)+A) (a • (1:M)+A) =
        (‖a‖^2:ℝ) • ginibreSchurFramePairing F S 1 1 +
        ginibreSchurFramePairing F S A A + a*ginibreSchurFramePairing F S A 1 +
        star (a*ginibreSchurFramePairing F S A 1) := by
    have hNorm : star a*a = ((‖a‖^2:ℝ):ℂ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [star_mul,h]
    unfold ginibreSchurFramePairing
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
      smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [Complex.real_smul,← hNorm]
    ring
  unfold ginibreSchurFrameCost
  rw [hPair]
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem ginibreSchurFrame_sum_mul_inv_sub_eq
    (F S : J → M) (e : Equiv.Perm J) (hS : ∀ i, IsUnit (S i).det)
    (hMean : ∀ i, S i=(1/3:ℂ) • (F i+F (e i)+F (e.symm i))) :
    (∑ i, F i*(S i)⁻¹)-(Fintype.card J:ℂ) • (1:M) =
      (1/3:ℂ) • ∑ i, (F i-F (e i))*((S i)⁻¹-(S (e i))⁻¹) := by
  let C (i : J) := (S i)⁻¹
  have hConst : ((Fintype.card J:ℂ) • (1:M)) = ∑ i, S i*C i := by
    have h (i : J) : S i*C i=1 := Matrix.mul_nonsing_inv _ (hS i)
    simp only [h,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have hLocal (i : J) : (F i-S i)*C i =
      (1/3:ℂ) • ((F i-F (e i))*C i+(F i-F (e.symm i))*C i) := by
    nth_rw 1 [hMean]
    rw [← Matrix.add_mul,← Matrix.smul_mul]
    congr 1
    module
  have hShift : (∑ i, (F i-F (e.symm i))*C i) = ∑ i, -(F i-F (e i))*C (e i) := by
    rw [← Equiv.sum_comp e (fun i ↦ (F i-F (e.symm i))*C i)]
    simp only [Equiv.symm_apply_apply,neg_sub]
  change (∑ i, F i*C i)-(Fintype.card J:ℂ) • (1:M)=
    (1/3:ℂ) • ∑ i, (F i-F (e i))*(C i-C (e i))
  rw [hConst,← Finset.sum_sub_distrib]
  simp_rw [← Matrix.sub_mul,hLocal,← Finset.smul_sum,Finset.sum_add_distrib,hShift]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_eq_add_neg,Matrix.neg_mul,Matrix.mul_add,Matrix.mul_neg]

theorem ginibreSchurFramePairing_scalar_error_eq
    (F S : J → M) (A : M) (e : Equiv.Perm J) (hS : ∀ i, IsUnit (S i).det)
    (hMean : ∀ i, S i=(1/3:ℂ) • (F i+F (e i)+F (e.symm i))) :
    ginibreSchurFramePairing F S A 1-(Fintype.card J:ℂ)*star A.trace =
      (1/3:ℂ)*∑ i, (Aᴴ*(F i-F (e i))*((S i)⁻¹-(S (e i))⁻¹)).trace := by
  have h := congrArg (fun D : M ↦ (Aᴴ*D).trace) (ginibreSchurFrame_sum_mul_inv_sub_eq F S e hS hMean)
  unfold ginibreSchurFramePairing
  simp only [Matrix.mul_one,Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,Matrix.trace_conjTranspose,Matrix.mul_sum,Matrix.trace_sum,← Matrix.mul_assoc] at h ⊢
  exact h

end NHBandPoisson
