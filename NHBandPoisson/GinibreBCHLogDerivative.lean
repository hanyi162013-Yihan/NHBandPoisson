module

public import NHBandPoisson.GinibreExpBCHDerivativeComparison

/-! Differentiating the local inverse of the exponential gives the BCH derivative estimate. -/

@[expose] public noncomputable section

open NormedSpace Filter
open scoped Topology

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exists_norm_ginibreLogProduct_fderiv_sub_BCH_le (L : A → A)
    (hL : ∀ᶠ z in 𝓝 (1:A), DifferentiableAt ℝ L z)
    (hInv : ∀ᶠ z in 𝓝 (1:A), exp (L z)=z)
    (hSize : ∃ M d : ℝ, 0<M ∧ 0<d ∧
      ∀ X Y : A, ∀ r : ℝ, ‖X‖≤r → ‖Y‖≤r → r≤d →
        ‖L (exp X*exp Y)-(X+Y)‖≤M*r^2) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ X Y H K : A, ∀ r : ℝ, ‖X‖<r → ‖Y‖<r → r≤δ →
        ‖fderiv ℝ (fun p : A × A ↦ L (exp p.1*exp p.2)) (X,Y) (H,K)-
          ginibreBCHDerivativeLinearPart X Y H K‖≤C*r^2*(‖H‖+‖K‖) := by
  obtain ⟨M,d,hM,hd,hApprox⟩ := hSize
  let G := Real.exp 1*(M+3)^2+(M+3)
  let B := Real.exp 1+2
  let C₀ := Real.exp 1*(2+B)+2*B+1
  let C₁ := 2*Real.exp 1*(M+3)^2+2*M+2
  have hG : 0<G := by dsimp [G]; positivity
  have hG' : 0<2*G := by positivity
  let f (p : A × A) := exp p.1*exp p.2
  have hExp : Continuous (exp : A → A) :=
    continuous_iff_continuousAt.mpr fun x ↦ (exp_analytic (𝕂:=ℝ) x).continuousAt
  have hF : Continuous f := (hExp.comp continuous_fst).mul (hExp.comp continuous_snd)
  have h0 : f 0=1 := by simp [f]
  have hT : Tendsto f (𝓝 (0:A × A)) (𝓝 (1:A)) := h0 ▸ hF.continuousAt
  obtain ⟨e,he,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hT.eventually (hL.and hInv))
  let δ := min (e/2) (min d (min 1 (min ((M+3)⁻¹) ((2*G)⁻¹))))
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨2*(C₀+C₁),δ,by dsimp [C₀,C₁,B]; positivity,hδ,fun X Y H K r hX hY hr ↦ ?_⟩
  have hr₀ : 0<r := (norm_nonneg X).trans_lt hX
  have hr₁ : r≤1 := hr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrd : r≤d := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrB : (M+3)*r≤1 := by
    have h := hr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hPos : 0<M+3 := by positivity
    have h' : r*(M+3)≤1 := (le_div_iff₀ hPos).mp (by simpa only [one_div] using h)
    rwa [mul_comm] at h'
  have hrG : G*r≤1/2 := by
    have h := hr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    have h' : r*(2*G)≤1 := (le_div_iff₀ hG').mp (by simpa only [one_div] using h)
    linarith only [show r*(2*G)≤1 from h']
  have hp : (X,Y) ∈ Metric.ball (0:A × A) e := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    have h := hr.trans (min_le_left _ _)
    exact max_lt (hX.trans (by linarith)) (hY.trans (by linarith))
  let Z := L (f (X,Y))
  let V := ginibreBCHDerivativeLinearPart X Y H K
  let W := fderiv ℝ (fun p : A × A ↦ L (f p)) (X,Y) (H,K)-V
  have hProd : DifferentiableAt ℝ f (X,Y) := by
    have dX := (exp_analytic (𝕂:=ℝ) X).differentiableAt
    have dY := (exp_analytic (𝕂:=ℝ) Y).differentiableAt
    exact (dX.comp (X,Y) differentiableAt_fst).mul (dY.comp (X,Y) differentiableAt_snd)
  have hDL : DifferentiableAt ℝ (fun p : A × A ↦ L (f p)) (X,Y) :=
    ((hBall _ hp).1).comp (X,Y) hProd
  have hDZ : DifferentiableAt ℝ (exp : A → A) Z := (exp_analytic (𝕂:=ℝ) Z).differentiableAt
  have hEq : f =ᶠ[𝓝 (X,Y)] ((exp : A → A) ∘ fun p ↦ L (f p)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with p hp'
    exact (hBall _ hp').2.symm
  have hChain := congrArg (fun D : A × A →L[ℝ] A ↦ D (H,K))
    ((hDZ.hasFDerivAt.comp (X,Y) hDL.hasFDerivAt).congr_of_eventuallyEq hEq).fderiv
  have hZ : ‖Z-(X+Y)‖≤M*r^2 := hApprox X Y r hX.le hY.le hrd
  have hZ' : ‖Z‖<(M+3)*r := by
    have hS : ‖X+Y‖≤2*r := (norm_add_le X Y).trans (by linarith only [hX,hY])
    have h := (norm_le_norm_sub_add Z (X+Y)).trans (add_le_add hZ hS)
    nlinarith [mul_nonneg (mul_nonneg hM.le hr₀.le) (sub_nonneg.mpr hr₁)]
  have hClose : ‖fderiv ℝ (exp : A → A) Z W-W‖≤(1/2:ℝ)*‖W‖ := by
    have h1 := norm_ginibreExp_fderiv_sub_firstOrder_le Z W hZ' hrB
    have h2 := norm_ginibreExpDerivativeLinearPart_sub_le Z W hZ'.le
    calc
      _ ≤ ‖fderiv ℝ (exp : A → A) Z W-ginibreExpDerivativeLinearPart Z W‖+
          ‖ginibreExpDerivativeLinearPart Z W-W‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Real.exp 1*((M+3)*r)^2*‖W‖+((M+3)*r)*‖W‖ := add_le_add h1 h2
      _ ≤ (G*r)*‖W‖ := by
        have h : Real.exp 1*((M+3)*r)^2+(M+3)*r ≤ G*r := by
          unfold G
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (sq_nonneg (M+3))) hr₀.le)
            (sub_nonneg.mpr hr₁)]
        simpa only [add_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg W)
      _ ≤ _ := mul_le_mul_of_nonneg_right hrG (norm_nonneg _)
  let U := ginibreExpDerivativeLinearPart X H+H*Y+ginibreExpDerivativeLinearPart Y K+X*K
  have hDW : ‖fderiv ℝ (exp : A → A) Z W‖≤(C₀+C₁)*r^2*(‖H‖+‖K‖) := by
    change fderiv ℝ f (X,Y) (H,K)=fderiv ℝ (exp : A → A) Z
      (fderiv ℝ (fun p : A × A ↦ L (f p)) (X,Y) (H,K)) at hChain
    dsimp only [W]
    rw [map_sub,← hChain]
    calc
      _ ≤ ‖fderiv ℝ f (X,Y) (H,K)-U‖+‖U-fderiv ℝ (exp : A → A) Z V‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₀*r^2*(‖H‖+‖K‖)+C₁*r^2*(‖H‖+‖K‖) := by
        refine add_le_add (norm_ginibreExpProduct_fderiv_sub_firstOrder_le X Y H K hX hY hr₁) ?_
        rw [norm_sub_rev]
        exact norm_ginibreExp_fderiv_comp_BCHDerivativeLinearPart_le X Y Z H K
          hr₀ hr₁ hM.le hX.le hY.le hZ hrB
      _ = _ := by ring
  change ‖W‖ ≤ _
  have hAbs := norm_le_norm_sub_add W (fderiv ℝ (exp : A → A) Z W)
  rw [norm_sub_rev W] at hAbs
  have h := hAbs.trans (add_le_add hClose hDW)
  linarith only [h]

end NHBandPoisson
