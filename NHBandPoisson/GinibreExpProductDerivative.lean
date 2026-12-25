module

public import NHBandPoisson.GinibreExpQuadraticDerivative

/-! The derivative of two multiplied exponentials through first order in their arguments. -/

@[expose] public noncomputable section

open NormedSpace
open scoped RightActions

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

def ginibreExpDerivativeLinearPart (X H : A) : A :=
  H+(1/2:ℝ) • (X*H+H*X)

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_ginibreExpDerivativeLinearPart_sub_le (X H : A) {r : ℝ} (hX : ‖X‖≤r) :
    ‖ginibreExpDerivativeLinearPart X H-H‖ ≤ r*‖H‖ := by
  rw [ginibreExpDerivativeLinearPart,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have h : ‖X*H+H*X‖ ≤ r*‖H‖+r*‖H‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg H)))
      ((norm_mul_le _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hX (norm_nonneg H))))
  linarith

theorem norm_ginibreExp_fderiv_mul_exp_le (X Y H : A) {r : ℝ}
    (hX : ‖X‖<r) (hY : ‖Y‖≤r) (hr : r≤1) :
    let B := Real.exp 1+2
    let C := Real.exp 1*(2+B)+2*B+1
    ‖fderiv ℝ (exp : A → A) X H*exp Y-(ginibreExpDerivativeLinearPart X H+H*Y)‖≤C*r^2*‖H‖ ∧
    ‖exp Y*fderiv ℝ (exp : A → A) X H-(ginibreExpDerivativeLinearPart X H+Y*H)‖≤C*r^2*‖H‖ := by
  let B := Real.exp 1+2
  let a := ginibreExpDerivativeLinearPart X H
  let p := fderiv ℝ (exp : A → A) X H
  let E := exp Y-1-Y
  have hr₀ : 0≤r := (norm_nonneg Y).trans hY
  have hB : 0≤B := by dsimp [B]; positivity
  have hP : ‖p-a‖≤Real.exp 1*r^2*‖H‖ := norm_ginibreExp_fderiv_sub_firstOrder_le X H hX hr
  have hA : ‖a-H‖≤r*‖H‖ := norm_ginibreExpDerivativeLinearPart_sub_le X H hX.le
  have hA' : ‖a‖≤2*‖H‖ := by
    calc
      _ ≤ ‖a-H‖+‖H‖ := norm_le_norm_sub_add _ _
      _ ≤ r*‖H‖+‖H‖ := add_le_add_left hA _
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (norm_nonneg H)]
  have hE : ‖E‖≤B*r^2 := norm_ginibreExp_sub_one_sub_le Y hY hr
  have hF : ‖exp Y‖≤2+B := by
    have hForm : exp Y=1+Y+E := by dsimp [E]; abel
    rw [hForm]
    calc
      _ ≤ ‖(1:A)‖+‖Y‖+‖E‖ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 1+r+B*r^2 := by rw [norm_one]; exact add_le_add (add_le_add_right hY _) hE
      _ ≤ _ := by nlinarith [mul_nonneg hB (sub_nonneg.mpr (pow_le_one₀ hr₀ hr : r^2≤1))]
  have hMul (U V : A) {u v : ℝ} (hU : ‖U‖≤u) (hV : ‖V‖≤v) :
      ‖U*V‖≤u*v ∧ ‖V*U‖≤u*v := by
    constructor
    · exact (norm_mul_le _ _).trans (mul_le_mul hU hV (norm_nonneg _) ((norm_nonneg _).trans hU))
    · rw [mul_comm u v]
      exact (norm_mul_le _ _).trans (mul_le_mul hV hU (norm_nonneg _) ((norm_nonneg _).trans hV))
  have hLeft : p*exp Y-(a+H*Y)=(p-a)*exp Y+a*E+(a-H)*Y := by dsimp [E]; noncomm_ring
  have hRight : exp Y*p-(a+Y*H)=exp Y*(p-a)+E*a+Y*(a-H) := by dsimp [E]; noncomm_ring
  dsimp only
  change ‖p*exp Y-(a+H*Y)‖≤_ ∧ ‖exp Y*p-(a+Y*H)‖≤_
  rw [hLeft,hRight]
  constructor
  · calc
      _ ≤ ‖(p-a)*exp Y‖+‖a*E‖+‖(a-H)*Y‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (Real.exp 1*r^2*‖H‖)*(2+B)+(2*‖H‖)*(B*r^2)+(r*‖H‖)*r :=
        add_le_add (add_le_add (hMul _ _ hP hF).1 (hMul _ _ hA' hE).1) (hMul _ _ hA hY).1
      _ = _ := by change _ = (Real.exp 1*(2+B)+2*B+1)*r^2*‖H‖; ring
  · calc
      _ ≤ ‖exp Y*(p-a)‖+‖E*a‖+‖Y*(a-H)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (Real.exp 1*r^2*‖H‖)*(2+B)+(2*‖H‖)*(B*r^2)+(r*‖H‖)*r :=
        add_le_add (add_le_add (hMul _ _ hP hF).2 (hMul _ _ hA' hE).2) (hMul _ _ hA hY).2
      _ = _ := by change _ = (Real.exp 1*(2+B)+2*B+1)*r^2*‖H‖; ring

theorem norm_ginibreExpProduct_fderiv_sub_firstOrder_le (X Y H K : A) {r : ℝ}
    (hX : ‖X‖<r) (hY : ‖Y‖<r) (hr : r≤1) :
    let B := Real.exp 1+2
    let C := Real.exp 1*(2+B)+2*B+1
    ‖fderiv ℝ (fun p : A × A ↦ exp p.1*exp p.2) (X,Y) (H,K)-
      (ginibreExpDerivativeLinearPart X H+H*Y+ginibreExpDerivativeLinearPart Y K+X*K)‖≤
        C*r^2*(‖H‖+‖K‖) := by
  let a (p : A × A) := exp p.1
  let b (p : A × A) := exp p.2
  have hX' : HasFDerivAt (exp : A → A) (fderiv ℝ (exp : A → A) X) X :=
    (exp_analytic (𝕂:=ℝ) X).differentiableAt.hasFDerivAt
  have hY' : HasFDerivAt (exp : A → A) (fderiv ℝ (exp : A → A) Y) Y :=
    (exp_analytic (𝕂:=ℝ) Y).differentiableAt.hasFDerivAt
  have ha : HasFDerivAt a ((fderiv ℝ (exp : A → A) X).comp (ContinuousLinearMap.fst ℝ A A)) (X,Y) :=
    hX'.comp (X,Y) hasFDerivAt_fst
  have hb : HasFDerivAt b ((fderiv ℝ (exp : A → A) Y).comp (ContinuousLinearMap.snd ℝ A A)) (X,Y) :=
    hY'.comp (X,Y) hasFDerivAt_snd
  have h := congrArg (fun L : A × A →L[ℝ] A ↦ L (H,K)) (ha.fun_mul' hb).fderiv
  change fderiv ℝ (fun p : A × A ↦ exp p.1*exp p.2) (X,Y) (H,K)=
    exp X*fderiv ℝ (exp : A → A) Y K+fderiv ℝ (exp : A → A) X H*exp Y at h
  let L := fderiv ℝ (exp : A → A) X H*exp Y
  let R := exp X*fderiv ℝ (exp : A → A) Y K
  let L₀ := ginibreExpDerivativeLinearPart X H+H*Y
  let R₀ := ginibreExpDerivativeLinearPart Y K+X*K
  have hL := (norm_ginibreExp_fderiv_mul_exp_le X Y H hX hY.le hr).1
  have hR := (norm_ginibreExp_fderiv_mul_exp_le Y X K hY hX.le hr).2
  rw [h]
  have hDiff : R+L-(L₀+ginibreExpDerivativeLinearPart Y K+X*K)=(L-L₀)+(R-R₀) := by
    unfold R₀
    abel
  change ‖R+L-(L₀+ginibreExpDerivativeLinearPart Y K+X*K)‖≤_
  rw [hDiff]
  calc
    _ ≤ ‖L-L₀‖+‖R-R₀‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hL hR).trans_eq (by ring)

end NHBandPoisson
