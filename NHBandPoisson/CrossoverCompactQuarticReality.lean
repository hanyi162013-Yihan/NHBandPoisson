module

public import NHBandPoisson.CrossoverCompactAngularQuartic

/-! The ordinary fourth-order compact action is real on Hermitian
increments. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem trace_im_eq_zero_of_conjTranspose (X : M) (hX : Xᴴ=X) :
    X.trace.im=0 := by
  have h := congrArg (fun A : M ↦ A.trace.im) hX
  simp only [Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_im] at h
  linarith

theorem crossoverCompactAngularLogQuartic_im_eq_zero (q : ℝ) (X Y : M)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (crossoverCompactAngularLogQuartic q X Y).im=0 := by
  let A := ginibreAngularDevLinear X Y
  let B := ginibreAngularDevQuadratic X Y
  let C := ginibreAngularDevCubic X Y
  let D := crossoverCompactAngularDevQuartic X Y
  have hA : Aᴴ= -A := conjTranspose_ginibreAngularDevLinear X Y hX hY
  have hB : Bᴴ=B := conjTranspose_ginibreAngularDevQuadratic X Y hX hY
  have hC : Cᴴ= -C := conjTranspose_ginibreAngularDevCubic X Y hX hY
  have hD : Dᴴ=D := by
    dsimp only [D,crossoverCompactAngularDevQuartic]
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_pow,
      Matrix.conjTranspose_pow,hX.eq,hY.eq]
    congr 1
    simp
  have h₂ : (B^2+(A*C+C*A)).trace.im=0 := by
    apply trace_im_eq_zero_of_conjTranspose
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_pow,Matrix.conjTranspose_mul,hA,hB,hC,
      Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    rw [add_comm (C*A)]
  have hA₂ : (A^2)ᴴ=A^2 := by
    rw [Matrix.conjTranspose_pow,hA,neg_sq]
  have h₃ : (A^2*B+(A*B)*A+B*A^2).trace.im=0 := by
    apply trace_im_eq_zero_of_conjTranspose
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,hA₂,hA,hB,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    noncomm_ring
  have h₄ : (A^4).trace.im=0 := by
    apply trace_im_eq_zero_of_conjTranspose
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Matrix.conjTranspose_pow,hA₂]
  change ((1-(q:ℂ))*D.trace+((q:ℂ)-1/2)*(B^2+(A*C+C*A)).trace+
    (1/3-(q:ℂ))*(A^2*B+(A*B)*A+B*A^2).trace+((q:ℂ)-1/4)*(A^4).trace).im=0
  have hHalf : (1/2:ℂ)=((1/2:ℝ):ℂ) := by norm_num
  have hThird : (1/3:ℂ)=((1/3:ℝ):ℂ) := by norm_num
  have hFourth : (1/4:ℂ)=((1/4:ℝ):ℂ) := by norm_num
  rw [hHalf,hThird,hFourth]
  simp only [Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.one_im,Complex.ofReal_im,
    sub_self,trace_im_eq_zero_of_conjTranspose _ hD,h₂,h₃,h₄,mul_zero,zero_mul,add_zero]

theorem crossoverCompactAngularLogQuartic_eq_real (q : ℝ) (X Y : M)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    crossoverCompactAngularLogQuartic q X Y=((crossoverCompactAngularLogQuartic q X Y).re:ℂ) := by
  apply Complex.ext <;> simp [crossoverCompactAngularLogQuartic_im_eq_zero q X Y hX hY]

end NHBandPoisson
