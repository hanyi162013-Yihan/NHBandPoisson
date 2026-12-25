module

public import NHBandPoisson.GinibreBCHExponential
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The derivative of the exponential's quadratic remainder is second order. -/

@[expose] public noncomputable section

open NormedSpace
open scoped BigOperators Topology RightActions

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem norm_ginibrePow_succ_sub_le (X Y : A) {r : ℝ} (hX : ‖X‖≤r) (hY : ‖Y‖≤r)
    (n : ℕ) : ‖X^(n+1)-Y^(n+1)‖≤((n+1:ℕ):ℝ)*r^n*‖X-Y‖ := by
  have h₀ := (norm_nonneg X).trans hX
  induction n with
  | zero => simp
  | succ n ih =>
    have hId : X^(n+1+1)-Y^(n+1+1) = (X^(n+1)-Y^(n+1))*X+Y^(n+1)*(X-Y) := by
      rw [pow_succ, pow_succ Y (n+1)]
      noncomm_ring
    change ‖X^(n+1+1)-Y^(n+1+1)‖ ≤ ((n+1+1:ℕ):ℝ)*r^(n+1)*‖X-Y‖
    rw [hId]
    calc
      _ ≤ ‖(X^(n+1)-Y^(n+1))*X‖+‖Y^(n+1)*(X-Y)‖ := norm_add_le _ _
      _ ≤ (((n+1:ℕ):ℝ)*r^n*‖X-Y‖)*r+r^(n+1)*‖X-Y‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul ih hX (norm_nonneg _) (by positivity)))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_pow_le Y _).trans (pow_le_pow_left₀ (norm_nonneg _) hY _)) (norm_nonneg _)))
      _ = _ := by push_cast; rw [pow_succ]; ring

def ginibreExpQuadraticRemainder (X : A) : A := exp X-(1+X+(1/2:ℝ) • X^2)

theorem norm_ginibreExpQuadraticRemainder_sub_le (X Y : A) {r : ℝ}
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) (hr : r≤1) :
    ‖ginibreExpQuadraticRemainder X-ginibreExpQuadraticRemainder Y‖≤Real.exp 1*r^2*‖X-Y‖ := by
  let f (x : A) (n : ℕ) := ((n.factorial:ℝ)⁻¹) • x^n
  have hSeries (x : A) : Summable (f x) := expSeries_summable' x
  have hNorm (x : A) : Summable (fun n ↦ ‖f x n‖) := norm_expSeries_summable' x
  have hP (x : A) : (∑ n ∈ Finset.range 3, f x n)=1+x+(1/2:ℝ) • x^2 := by
    simp [Finset.sum_range_succ,f,Nat.factorial,one_div]
  have hR (x : A) : ginibreExpQuadraticRemainder x=∑' n, f x (n+3) := by
    rw [ginibreExpQuadraticRemainder,← hP,← (exp_series_hasSum_exp' (𝕂:=ℝ) x).tsum_eq]
    change (∑' n, f x n)-(∑ n ∈ Finset.range 3, f x n)=_
    rw [← (hSeries x).sum_add_tsum_nat_add 3,add_sub_cancel_left]
  have hTail (x : A) : Summable (fun n ↦ f x (n+3)) := (summable_nat_add_iff 3).mpr (hSeries x)
  have hPos (x : A) : Summable (fun n ↦ ‖f x (n+3)‖) := (summable_nat_add_iff 3).mpr (hNorm x)
  have hSub : Summable (fun n ↦ ‖f X (n+3)-f Y (n+3)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _) ((hPos X).add (hPos Y))
  have hr₀ := (norm_nonneg X).trans hX
  let e (n : ℕ) := (n.factorial:ℝ)⁻¹
  have he : HasSum e (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [e,one_pow,smul_eq_mul,mul_one] using exp_series_hasSum_exp' (𝕂:=ℝ) (1:ℝ)
  have hPoint (n : ℕ) : ‖f X (n+3)-f Y (n+3)‖ ≤ (r^2*‖X-Y‖)*e n := by
    have hn : (0:ℝ)<n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hn₂ : (0:ℝ)<(n+2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hFac : ((n+3).factorial:ℝ)⁻¹*((n+3:ℕ):ℝ) = ((n+2).factorial:ℝ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul]
      field_simp
    have hMono : ((n+2).factorial:ℝ)⁻¹≤e n :=
      inv_anti₀ hn (by exact_mod_cast Nat.factorial_le (by omega : n≤n+2))
    have hPow : r^(n+2)≤r^2 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (sq_nonneg r) (pow_le_one₀ hr₀ hr)
    unfold f
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ((n+3).factorial:ℝ)⁻¹*(((n+3:ℕ):ℝ)*r^(n+2)*‖X-Y‖) :=
        mul_le_mul_of_nonneg_left (norm_ginibrePow_succ_sub_le X Y hX hY (n+2)) (by positivity)
      _ = ((n+2).factorial:ℝ)⁻¹*r^(n+2)*‖X-Y‖ := by rw [← hFac]; ring
      _ ≤ e n*r^2*‖X-Y‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul hMono hPow (pow_nonneg hr₀ _) (by unfold e; positivity)) (norm_nonneg _)
      _ = _ := by ring
  rw [hR,hR,← (hTail X).tsum_sub (hTail Y)]
  refine (norm_tsum_le_tsum_norm hSub).trans ?_
  have h := hSub.tsum_le_tsum hPoint (he.summable.mul_left (r^2*‖X-Y‖))
  rw [tsum_mul_left,he.tsum_eq] at h
  exact h.trans_eq (by ring)

theorem norm_fderiv_ginibreExpQuadraticRemainder_le (X : A) {r : ℝ}
    (hX : ‖X‖<r) (hr : r≤1) :
    ‖fderiv ℝ (ginibreExpQuadraticRemainder : A → A) X‖≤Real.exp 1*r^2 := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  have hBall : Metric.ball (0:A) r ∈ 𝓝 X :=
    Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hX)
  filter_upwards [hBall] with Y hY
  have hY' : ‖Y‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hY
  exact norm_ginibreExpQuadraticRemainder_sub_le Y X hY'.le hX.le hr

theorem norm_ginibreExp_fderiv_sub_firstOrder_le (X H : A) {r : ℝ}
    (hX : ‖X‖<r) (hr : r≤1) :
    ‖fderiv ℝ (exp : A → A) X H - (H+(1/2:ℝ) • (X*H+H*X))‖ ≤
      Real.exp 1*r^2*‖H‖ := by
  have hId : HasFDerivAt (id : A → A) (1 : A →L[ℝ] A) X := hasFDerivAt_id X
  have hOne := hasFDerivAt_const (𝕜:=ℝ) (1:A) X
  have hExp : HasFDerivAt (exp : A → A) (fderiv ℝ (exp : A → A) X) X :=
    (exp_analytic (𝕂:=ℝ) X).differentiableAt.hasFDerivAt
  have hPoly := (hOne.add hId).add ((hId.fun_mul' hId).const_smul (1/2:ℝ))
  have hRem := hExp.sub hPoly
  change HasFDerivAt (fun y : A ↦ exp y-(1+y+(1/2:ℝ) • (y*y))) _ X at hRem
  have hFun : (fun y : A ↦ exp y-(1+y+(1/2:ℝ) • (y*y))) =
      ginibreExpQuadraticRemainder := by
    funext y
    simp only [ginibreExpQuadraticRemainder,pow_two]
  rw [hFun] at hRem
  have hDeriv :
      fderiv ℝ (ginibreExpQuadraticRemainder : A → A) X H =
        fderiv ℝ (exp : A → A) X H-(H+(1/2:ℝ) • (X*H+H*X)) := by
    have h := congrArg (fun L : A →L[ℝ] A ↦ L H) hRem.fderiv
    change fderiv ℝ (ginibreExpQuadraticRemainder : A → A) X H =
      fderiv ℝ (exp : A → A) X H-(0+H+(1/2:ℝ) • (X*H+H*X)) at h
    simpa only [zero_add] using h
  rw [← hDeriv]
  exact ((fderiv ℝ (ginibreExpQuadraticRemainder : A → A) X).le_opNorm H).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_ginibreExpQuadraticRemainder_le X hX hr) (norm_nonneg _))

end NHBandPoisson
