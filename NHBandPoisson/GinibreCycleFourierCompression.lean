module

public import NHBandPoisson.GinibreCycleFourier
public import Mathlib.Algebra.Field.GeomSum

/-! The Fourier complement of the constant mode carries the exact cyclic normalizing determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def ginibreCycleRoot (n : ℕ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I/(n:ℂ))

theorem isPrimitiveRoot_ginibreCycleRoot {n : ℕ} (hn : n≠0) :
    IsPrimitiveRoot (ginibreCycleRoot n) n :=
  Complex.isPrimitiveRoot_exp _ hn

theorem ginibreCycleRoot_power (n j : ℕ) :
    ginibreCycleRoot n^j = Complex.exp (((2*Real.pi*j/n:ℝ):ℂ)*Complex.I) := by
  unfold ginibreCycleRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ginibreCycleRoot_average_eq_fourierValue (n j : ℕ) :
    (1+ginibreCycleRoot n^j+(ginibreCycleRoot n^j)⁻¹)/3 =
      (cycleAveragingFourierValue n j:ℂ) := by
  let θ : ℝ := 2*Real.pi*j/n
  have h : -((θ:ℂ)*Complex.I)=((-θ:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [ginibreCycleRoot_power,← Complex.exp_neg,h]
  change (1+Complex.exp ((θ:ℂ)*Complex.I)+Complex.exp (((-θ:ℝ):ℂ)*Complex.I))/3 =
    (((1+2*Real.cos θ)/3:ℝ):ℂ)
  have hE : Complex.exp ((θ:ℂ)*Complex.I)+Complex.exp (((-θ:ℝ):ℂ)*Complex.I) =
      (2*Real.cos θ:ℝ) := by
    apply Complex.ext
    · rw [Complex.add_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,Real.cos_neg]
      ring
    · rw [Complex.add_im,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Complex.ofReal_im,Real.sin_neg]
      ring
  rw [add_assoc,hE]
  push_cast
  ring

theorem ginibreCycleAveragingComplex_fourierValue (l : ℕ) :
    ginibreCycleAveragingComplex (l+1)*ginibreCycleFourierMatrix (l+1) (ginibreCycleRoot (l+1)) =
      ginibreCycleFourierMatrix (l+1) (ginibreCycleRoot (l+1))*
        Matrix.diagonal (fun j : Fin (l+1) ↦ (cycleAveragingFourierValue (l+1) j:ℂ)) := by
  rw [ginibreCycleAveragingComplex_fourier (isPrimitiveRoot_ginibreCycleRoot (Nat.succ_ne_zero l))]
  congr 2
  funext j
  exact ginibreCycleRoot_average_eq_fourierValue (l+1) j

theorem ginibreCycleFourierMatrix_zero_col (l : ℕ) (ζ : ℂ) (i : Fin (l+1)) :
    ginibreCycleFourierMatrix (l+1) ζ i 0=1 := by
  simp [ginibreCycleFourierMatrix,Matrix.vandermonde_apply]

theorem sum_ginibreCycleFourierMatrix_col_eq_zero {l : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (l+1)) (j : Fin (l+1)) (hj : j≠0) :
    (∑ i : Fin (l+1), ginibreCycleFourierMatrix (l+1) ζ i j)=0 := by
  have hOne : ζ^(j:ℕ)≠1 := by
    intro h
    apply hj
    apply Fin.ext
    exact hζ.pow_inj j.isLt (Nat.succ_pos l) (by simpa using h)
  have hPow : (ζ^(j:ℕ))^(l+1)=1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  have h (i : Fin (l+1)) : ginibreCycleFourierMatrix (l+1) ζ i j=(ζ^(j:ℕ))^(i:ℕ) := by
    rw [ginibreCycleFourierMatrix,Matrix.vandermonde_apply,← pow_mul,← pow_mul,Nat.mul_comm]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range,geom_sum_eq hOne,hPow,sub_self,zero_div]

def ginibreAngularHessianComplex (n : ℕ) (q : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (1-ginibreCycleAveragingComplex n)*(1+((1-2*q:ℝ):ℂ) • ginibreCycleAveragingComplex n)

theorem ginibreAngularHessianComplex_fourierValue (l : ℕ) (q : ℝ) :
    let F := ginibreCycleFourierMatrix (l+1) (ginibreCycleRoot (l+1))
    F⁻¹*ginibreAngularHessianComplex (l+1) q*F =
      Matrix.diagonal (fun j : Fin (l+1) ↦
        (((1-cycleAveragingFourierValue (l+1) j)*(1+(1-2*q)*cycleAveragingFourierValue (l+1) j):ℝ):ℂ)) := by
  let F := ginibreCycleFourierMatrix (l+1) (ginibreCycleRoot (l+1))
  let P := ginibreCycleAveragingComplex (l+1)
  let D := Matrix.diagonal (fun j : Fin (l+1) ↦ (cycleAveragingFourierValue (l+1) j:ℂ))
  let c : ℂ := ((1-2*q:ℝ):ℂ)
  have hF : IsUnit F.det := isUnit_det_ginibreCycleFourierMatrix
    (isPrimitiveRoot_ginibreCycleRoot (Nat.succ_ne_zero l))
  have hP : P*F=F*D := ginibreCycleAveragingComplex_fourierValue l
  have hL : (1-P)*F=F*(1-D) := by rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hP]
  have hR : (1+c • P)*F=F*(1+c • D) := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,hP]
  change F⁻¹*((1-P)*(1+c • P))*F=_
  rw [Matrix.mul_assoc F⁻¹,Matrix.mul_assoc (1-P),hR,← Matrix.mul_assoc (1-P),hL,
    Matrix.mul_assoc F _ _,← Matrix.mul_assoc F⁻¹ F,Matrix.nonsing_inv_mul _ hF,Matrix.one_mul]
  have hD (j : Fin (l+1)) : (1-D) j j=(1-cycleAveragingFourierValue (l+1) j:ℂ) := by
    simp [D]
  have hD₁ : 1-D=Matrix.diagonal (fun j : Fin (l+1) ↦ (1-cycleAveragingFourierValue (l+1) j:ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [D,h,Matrix.one_apply]
  have hD₂ : 1+c • D =
      Matrix.diagonal (fun j : Fin (l+1) ↦ (1+c*(cycleAveragingFourierValue (l+1) j:ℂ))) := by
    ext i j
    by_cases h : i=j <;> simp [D,h,Matrix.one_apply]
  rw [hD₁,hD₂,Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  dsimp [c]
  push_cast
  rfl

def ginibreAngularHessianNonconstant (l : ℕ) (q : ℝ) : Matrix (Fin l) (Fin l) ℂ :=
  let F := ginibreCycleFourierMatrix (l+1) (ginibreCycleRoot (l+1))
  (F⁻¹*ginibreAngularHessianComplex (l+1) q*F).submatrix Fin.succ Fin.succ

theorem det_ginibreAngularHessianNonconstant (l : ℕ) (q : ℝ) :
    (ginibreAngularHessianNonconstant l q).det =
      ∏ j ∈ Finset.range l, (((1-cycleAveragingFourierValue (l+1) (j+1))*
        (1+(1-2*q)*cycleAveragingFourierValue (l+1) (j+1)):ℝ):ℂ) := by
  unfold ginibreAngularHessianNonconstant
  have h := ginibreAngularHessianComplex_fourierValue l q
  dsimp only at h ⊢
  rw [h]
  have hdiag (d : Fin (l+1) → ℂ) :
      (Matrix.diagonal d).submatrix Fin.succ Fin.succ=Matrix.diagonal (fun j ↦ d j.succ) := by
    ext i j
    simp [Matrix.submatrix_apply,Matrix.diagonal_apply]
  rw [hdiag,Matrix.det_diagonal]
  exact Fin.prod_univ_eq_prod_range (fun j : ℕ ↦
    (((1-cycleAveragingFourierValue (l+1) (j+1))*
      (1+(1-2*q)*cycleAveragingFourierValue (l+1) (j+1)):ℝ):ℂ)) l

end NHBandPoisson
