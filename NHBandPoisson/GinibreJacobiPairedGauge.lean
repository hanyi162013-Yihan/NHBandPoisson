module

public import NHBandPoisson.GinibreFlatCycleJacobiBorder
public import NHBandPoisson.GinibreRingAugmentedGauge

/-! A paired gauge acts on the normal space by two finite matrices.
Their determinants account for the change of Jacobi compression. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
local notation "M" => Matrix I I ℂ

theorem det_ginibreJacobiBorder_eq_of_paired_gauge (T P Q : M) (W : Matrix I X ℂ)
    (p q : Matrix X X ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hS : P*W=W*p) (hR : Qᴴ*W=W*q) (hD : star q.det*p.det=1) :
    (Wᴴ*T⁻¹*W).det=(Wᴴ*(P*T*Q)⁻¹*W).det := by
  let G := P*T*Q
  have hInv : T⁻¹=Q*G⁻¹*P := by
    unfold G
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc Q,
      Matrix.mul_nonsing_inv _ hQ,Matrix.one_mul,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hP,Matrix.mul_one]
  have hAdj : Wᴴ*Q=qᴴ*Wᴴ := by
    have h := congrArg Matrix.conjTranspose hR
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using h
  have he : Wᴴ*T⁻¹*W=qᴴ*(Wᴴ*G⁻¹*W)*p := by
    rw [hInv]
    calc
      _ = (Wᴴ*Q)*G⁻¹*(P*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAdj,hS]; simp only [Matrix.mul_assoc]
  change (Wᴴ*T⁻¹*W).det=(Wᴴ*G⁻¹*W).det
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
  rw [mul_right_comm (star q.det),hD,one_mul]

end NHBandPoisson
