module

public import NHBandPoisson.GinibreCycleFourierCompression
public import NHBandPoisson.GinibreCyclicFilterDeterminant

/-! The determinant of the angular Hessian on nonconstant Fourier
modes is the square of the cyclic filter determinant times its scale. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem ginibreAngularMassive_eq_filter_norm_sq
    (L j : ℕ) (q : ℝ) (hq : 0 ≤ q) (hBulk : q < 1) :
    let b₀ := ginibreAngularIncrementWeight q
    let b₁ := 1-b₀
    1+(1-2*q)*cycleAveragingFourierValue L j =
      (2*(1-q))*‖(b₁:ℂ)+(b₀:ℂ)*ginibreCycleRoot L^j‖^2 := by
  intro b₀ b₁
  obtain ⟨hSq,hCross⟩ := ginibreAngularIncrementWeight_coefficients q hq hBulk
  change ((1-q)/3)*(b₀^2+b₁^2)=(2-q)/9 at hSq
  change ((1-q)/3)*(2*b₀*b₁)=(1-2*q)/9 at hCross
  let θ := 2*Real.pi*j/L
  have hNorm : ‖(b₁:ℂ)+(b₀:ℂ)*ginibreCycleRoot L^j‖^2 =
      b₀^2+b₁^2+(2*b₀*b₁)*Real.cos θ := by
    rw [ginibreCycleRoot_power,← Complex.normSq_eq_norm_sq]
    change Complex.normSq ((b₁:ℂ)+(b₀:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) = _
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,zero_mul,sub_zero,add_zero,zero_add,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    linear_combination b₀^2 * Real.sin_sq_add_cos_sq θ
  rw [hNorm]
  calc
    _ = 6*(((1-q)/3)*(b₀^2+b₁^2))+6*(((1-q)/3)*(2*b₀*b₁))*Real.cos θ := by
      rw [hSq,hCross]
      unfold cycleAveragingFourierValue θ
      ring
    _ = _ := by ring

private theorem ginibreCyclicFilter_det_eq_fourier_product
    (l : ℕ) (b₀ b₁ : ℝ) :
    (((ginibreCyclicFilterMatrix (l+1) b₀ b₁).det : ℝ):ℂ) =
      ∏ j : Fin (l+1), ((b₁:ℂ)+(b₀:ℂ)*ginibreCycleRoot (l+1)^j.val) := by
  let n := l+1
  let P := ginibreForwardShiftComplex n
  let A := (b₁:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)+(b₀:ℂ) • P
  let Φ := ginibreCyclicFilterMatrix n b₀ b₁
  let F := ginibreCycleFourierMatrix n (ginibreCycleRoot n)
  let eigen (j : Fin n) := (b₁:ℂ)+(b₀:ℂ)*ginibreCycleRoot n^j.val
  have hA : A=(Complex.ofRealHom.mapMatrix Φ).transpose := by
    have hp : (ginibreCyclicShiftMatrix n).transpose=(finRotate n).permMatrix ℝ := by
      unfold ginibreCyclicShiftMatrix
      rw [Matrix.transpose_permMatrix]
      rfl
    have hΦ : Φ.transpose=b₁ • (1 : Matrix (Fin n) (Fin n) ℝ)+b₀ • (finRotate n).permMatrix ℝ := by
      unfold Φ
      rw [ginibreCyclicFilterMatrix_eq_shift,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
        Matrix.transpose_one,hp]
    ext i j
    have hEntry := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B i j) hΦ
    change Φ j i=(b₁ • (1 : Matrix (Fin n) (Fin n) ℝ)+b₀ • (finRotate n).permMatrix ℝ) i j at hEntry
    change A i j=((Φ j i:ℝ):ℂ)
    rw [hEntry]
    simp only [A,P,ginibreForwardShiftComplex,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.ofReal_add,Complex.ofReal_mul]
    simp only [Matrix.one_apply,PEquiv.toMatrix_apply]
    split_ifs <;> simp
  have hPrim : IsPrimitiveRoot (ginibreCycleRoot n) n :=
    isPrimitiveRoot_ginibreCycleRoot (Nat.succ_ne_zero l)
  have hSpec : A*F=F*Matrix.diagonal eigen := by
    have hP := ginibreForwardShiftComplex_fourier hPrim
    change P*F=F*Matrix.diagonal (fun j : Fin n ↦ ginibreCycleRoot n^j.val) at hP
    unfold A
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,hP]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,eigen]
    ring
  have hEq := congrArg Matrix.det hSpec
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm F.det] at hEq
  have hDet : A.det=∏ j : Fin n, eigen j :=
    mul_right_cancel₀ (isUnit_det_ginibreCycleFourierMatrix hPrim).ne_zero hEq
  rw [hA,Matrix.det_transpose,← Complex.ofRealHom.map_det] at hDet
  exact hDet

theorem det_ginibreAngularHessianNonconstant_eq_filter
    (l : ℕ) (q : ℝ) (hq : 0 ≤ q) (hBulk : q < 1) :
    let b₀ := ginibreAngularIncrementWeight q
    let b₁ := 1-b₀
    let d := (ginibreCyclicFilterMatrix (l+1) b₀ b₁).det
    (ginibreAngularHessianNonconstant l q).det =
      (((l+1:ℕ):ℝ)^2*(2*(1-q)/3)^l*d^2:ℝ) := by
  intro b₀ b₁ d
  let B (j : ℕ) := (b₁:ℂ)+(b₀:ℂ)*ginibreCycleRoot (l+1)^j
  have hB₀ : B 0=1 := by unfold B b₁; push_cast; simp
  have hDet : (d:ℂ)=∏ j ∈ Finset.range l, B (j+1) := by
    have h := ginibreCyclicFilter_det_eq_fourier_product l b₀ b₁
    change (d:ℂ)=∏ j : Fin (l+1), B j.val at h
    rw [Fin.prod_univ_eq_prod_range,Finset.prod_range_succ',hB₀,mul_one] at h
    exact h
  have hProd : (∏ j ∈ Finset.range l, ‖B (j+1)‖^2)=d^2 := by
    rw [Finset.prod_pow,← norm_prod,← hDet,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hMass (j : ℕ) : 1+(1-2*q)*cycleAveragingFourierValue (l+1) (j+1)=
      (2*(1-q))*‖B (j+1)‖^2 := ginibreAngularMassive_eq_filter_norm_sq (l+1) (j+1) q hq hBulk
  have hM : (∏ j ∈ Finset.range l, (1+(1-2*q)*cycleAveragingFourierValue (l+1) (j+1))) =
      (2*(1-q))^l*d^2 := by
    simp_rw [hMass]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,hProd]
  rw [det_ginibreAngularHessianNonconstant,← Complex.ofReal_prod]
  apply congrArg Complex.ofReal
  rw [Finset.prod_mul_distrib,prod_one_sub_cycleAveragingFourierValue,hM,div_pow]
  ring

end NHBandPoisson
