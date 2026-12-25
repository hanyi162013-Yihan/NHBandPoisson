module

public import NHBandPoisson.GinibreExpProductDerivative

/-! The chain rule applied to the quadratic BCH approximation matches the product derivative. -/

@[expose] public noncomputable section

open NormedSpace

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

def ginibreBCHDerivativeLinearPart (X Y H K : A) : A :=
  H+K+(1/2:ℝ) • (H*Y+X*K-K*X-Y*H)

omit [NormOneClass A] [CompleteSpace A] in
theorem ginibreBCHDerivativeLinearPart_comp_expDerivativeLinearPart (X Y H K : A) :
    ginibreBCHDerivativeLinearPart X Y H K +
      (1/2:ℝ) • ((X+Y)*(H+K)+(H+K)*(X+Y)) =
    ginibreExpDerivativeLinearPart X H+H*Y+ginibreExpDerivativeLinearPart Y K+X*K := by
  unfold ginibreBCHDerivativeLinearPart ginibreExpDerivativeLinearPart
  simp only [add_mul,mul_add,smul_add,smul_sub]
  module

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_ginibreBCHDerivativeLinearPart_sub_le (X Y H K : A) {r : ℝ}
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) :
    ‖ginibreBCHDerivativeLinearPart X Y H K-(H+K)‖≤r*(‖H‖+‖K‖) := by
  rw [ginibreBCHDerivativeLinearPart,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hMul (U V : A) (hU : ‖U‖≤r) : ‖U*V‖≤r*‖V‖ ∧ ‖V*U‖≤r*‖V‖ := by
    constructor
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    · rw [mul_comm]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
  have h : ‖H*Y+X*K-K*X-Y*H‖ ≤ (r*‖H‖+r*‖K‖)+r*‖K‖+r*‖H‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (hMul Y H hY).1)
    exact add_le_add ((norm_add_le _ _).trans
      (add_le_add (hMul Y H hY).2 (hMul X K hX).1)) (hMul X K hX).2
  linarith

theorem norm_ginibreExp_fderiv_comp_BCHDerivativeLinearPart_le (X Y Z H K : A)
    {r M : ℝ} (hr₀ : 0<r) (hr₁ : r≤1) (hM : 0≤M)
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) (hZ : ‖Z-(X+Y)‖≤M*r^2) (hrB : (M+3)*r≤1) :
    ‖fderiv ℝ (exp : A → A) Z (ginibreBCHDerivativeLinearPart X Y H K) -
      (ginibreExpDerivativeLinearPart X H+H*Y+ginibreExpDerivativeLinearPart Y K+X*K)‖ ≤
      (2*Real.exp 1*(M+3)^2+2*M+2)*r^2*(‖H‖+‖K‖) := by
  let V := ginibreBCHDerivativeLinearPart X Y H K
  let U := H+K
  let S := X+Y
  let P := ‖H‖+‖K‖
  have hP : 0≤P := by dsimp [P]; positivity
  have hZS : ‖Z-S‖≤M*r^2 := hZ
  have hS : ‖S‖≤2*r := (norm_add_le X Y).trans (by linarith)
  have hDU : ‖V-U‖≤r*P := norm_ginibreBCHDerivativeLinearPart_sub_le X Y H K hX hY
  have hV : ‖V‖≤2*P := by
    calc
      _ ≤ ‖V-U‖+‖U‖ := norm_le_norm_sub_add _ _
      _ ≤ r*P+P := add_le_add hDU (norm_add_le _ _)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) hP]
  have hZ' : ‖Z‖ < (M+3)*r := by
    have h := (norm_le_norm_sub_add Z S).trans (add_le_add hZS hS)
    nlinarith [mul_nonneg (mul_nonneg hM hr₀.le) (sub_nonneg.mpr hr₁)]
  let T := Z*V+V*Z-(S*U+U*S)
  have hT : ‖T‖≤(4*M+4)*r^2*P := by
    have hForm : T=(Z-S)*V+S*(V-U)+V*(Z-S)+(V-U)*S := by dsimp [T]; noncomm_ring
    have hA : ‖(Z-S)*V‖≤M*r^2*(2*P) := (norm_mul_le _ _).trans
      (mul_le_mul hZS hV (norm_nonneg _) (by positivity))
    have hB : ‖S*(V-U)‖≤(2*r)*(r*P) := (norm_mul_le _ _).trans
      (mul_le_mul hS hDU (norm_nonneg _) (by positivity))
    have hC : ‖V*(Z-S)‖≤M*r^2*(2*P) := by
      rw [mul_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul hV hZS (norm_nonneg _) (by positivity))
    have hD : ‖(V-U)*S‖≤(2*r)*(r*P) := by
      rw [mul_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul hDU hS (norm_nonneg _) (by positivity))
    rw [hForm]
    calc
      _ ≤ ‖(Z-S)*V‖+‖S*(V-U)‖+‖V*(Z-S)‖+‖(V-U)*S‖ :=
        (norm_add_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ M*r^2*(2*P)+(2*r)*(r*P)+M*r^2*(2*P)+(2*r)*(r*P) :=
        add_le_add (add_le_add (add_le_add hA hB) hC) hD
      _ = _ := by ring
  have hEq := ginibreBCHDerivativeLinearPart_comp_expDerivativeLinearPart X Y H K
  rw [← hEq]
  change ‖fderiv ℝ (exp : A → A) Z V-(V+(1/2:ℝ) • (S*U+U*S))‖≤_
  have hRewrite :
      fderiv ℝ (exp : A → A) Z V-(V+(1/2:ℝ) • (S*U+U*S)) =
      (fderiv ℝ (exp : A → A) Z V-(V+(1/2:ℝ) • (Z*V+V*Z)))+(1/2:ℝ) • T := by
    dsimp [T]
    rw [smul_sub]
    abel
  rw [hRewrite]
  have hRem := norm_ginibreExp_fderiv_sub_firstOrder_le Z V hZ' hrB
  have hHalf : ‖(1/2:ℝ) • T‖≤(1/2:ℝ)*((4*M+4)*r^2*P) := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    exact mul_le_mul_of_nonneg_left hT (by norm_num)
  calc
    _ ≤ ‖_‖+‖(1/2:ℝ) • T‖ := norm_add_le _ _
    _ ≤ Real.exp 1*((M+3)*r)^2*(2*P)+(1/2:ℝ)*((4*M+4)*r^2*P) :=
      add_le_add (hRem.trans (mul_le_mul_of_nonneg_left hV (by positivity))) hHalf
    _ = _ := by change _ = _*r^2*P; ring

end NHBandPoisson
