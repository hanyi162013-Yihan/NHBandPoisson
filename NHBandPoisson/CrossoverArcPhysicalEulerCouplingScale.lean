module

public import NHBandPoisson.CrossoverArcIdealPhysicalEuler

/-! The asymmetric physical couplings have the same Euler determinant
as their symmetric rescaling. Their product fixes the Brownian time. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem det_crossoverArcEulerReadout_rescale (r s δ c : ℂ) (hc : c≠0) (p q : ℕ→ℂ) (n : ℕ) :
    (crossoverArcEulerReadout (c*r) (c⁻¹*s) δ p q n).det=
      (crossoverArcEulerReadout r s δ p q n).det := by
  let D := Matrix.diagonal (![c,1] : Fin 2→ℂ)
  let E (j : ℕ) : M := Matrix.diagonal ![p j,q j]
  let A (j : ℕ) : M := 1+δ • (crossoverArcBipartiteCoupling r s*E j)
  let B (j : ℕ) : M := 1+δ • (crossoverArcBipartiteCoupling (c*r) (c⁻¹*s)*E j)
  have hB (j : ℕ) : B j*D=D*A j := by
    ext i k
    simp only [D,E,A,B,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fin_cases i <;> fin_cases k <;> simp [crossoverArcBipartiteCoupling] <;> field_simp [hc]
  let Y := crossoverArcEulerTransfer r s δ p q
  let Z := crossoverArcEulerTransfer (c*r) (c⁻¹*s) δ p q
  have hY (j : ℕ) : Z j*D=D*Y j := by
    induction j with
    | zero => simp [Z,Y,crossoverArcEulerTransfer]
    | succ j ih =>
      change B j*Z j*D=D*(A j*Y j)
      rw [Matrix.mul_assoc,ih,← Matrix.mul_assoc,hB,Matrix.mul_assoc]
  have hDE (j : ℕ) : E j*D=D*E j := by
    simp only [D,E,Matrix.diagonal_mul_diagonal,mul_comm]
  have hS : crossoverArcEulerReadout (c*r) (c⁻¹*s) δ p q n*D=
      D*crossoverArcEulerReadout r s δ p q n := by
    unfold crossoverArcEulerReadout
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    apply congrArg (δ • ·)
    apply Finset.sum_congr rfl
    intro j _
    change E j*Z j*D=D*(E j*Y j)
    rw [Matrix.mul_assoc,hY,← Matrix.mul_assoc,hDE,Matrix.mul_assoc]
  have hD : D.det=c := by simp [D,Matrix.det_diagonal,Fin.prod_univ_two]
  have h := congrArg Matrix.det hS
  rw [Matrix.det_mul,Matrix.det_mul,hD] at h
  exact mul_right_cancel₀ hc (h.trans (mul_comm _ _))

theorem crossoverArcPhysicalEulerCoupling_mul {L W : ℝ} (hL : 0<L) (hW : 0<W)
    (ε w : ℂ) (hε : W*L*‖ε‖^2=1) :
    let δ := ((L⁻¹:ℝ):ℂ)
    (- (ε*w)/δ)*(-((3/2:ℂ)*conj (ε*w))/δ)=
      (((3/2:ℝ)*(L/W)*‖w‖^2:ℝ):ℂ) := by
  intro δ
  have hδ : δ≠0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hL.ne')
  have hN : ‖ε‖^2=1/(W*L) := by
    apply (eq_div_iff (mul_ne_zero hW.ne' hL.ne')).mpr
    rw [mul_comm]
    exact hε
  calc
    _ = ((3/2:ℂ)*((ε*w)*conj (ε*w)))/δ^2 := by field_simp [hδ]
    _ = (((3/2:ℝ)*(L/W)*‖w‖^2:ℝ):ℂ) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,mul_pow,hN,← Complex.ofReal_pow,
        ← show ((3/2:ℝ):ℂ)=(3/2:ℂ) by norm_num,← Complex.ofReal_mul,← Complex.ofReal_div]
      apply congrArg Complex.ofReal
      field_simp [hL.ne',hW.ne']
      <;> ring

end NHBandPoisson
