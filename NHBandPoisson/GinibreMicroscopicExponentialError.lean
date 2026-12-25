module

public import NHBandPoisson.GinibreMicroscopicSourceHeatComparison
public import NHBandPoisson.GinibreAngularHeatCutoff
public import NHBandPoisson.GinibreCayleyMeasurable

/-! The microscopic trace estimate is stable after exponentiation and
multiplication by the complex angular correction. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem continuous_ginibreRingAngularLower (i : Fin (l+1)) :
    Continuous (fun y : Fin (l+1) → G ↦ ginibreRingAngularLower y i) :=
  continuous_finsetSum _ fun j _ ↦ (continuous_const_smul (ginibreRingOrdinaryWeight j i)).comp
    (continuous_subtype_val.comp (continuous_apply j)).matrix_conjTranspose

theorem measurable_ginibreCenteredMicroscopicTrace (a : ℂ) (v : Fin k → ℂ) (W : ℝ) :
    Measurable (ginibreCenteredMicroscopicTrace (l:=l) a v W) := by
  let Y (j : Fin (l+1)) (y : Fin (l+1) → G) : M := (y j).val
  have hY (j : Fin (l+1)) : Continuous (Y j) := continuous_subtype_val.comp (continuous_apply j)
  have hL (i : Fin (l+1)) : Continuous (fun y : Fin (l+1) → G ↦ ginibreRingAngularLower y i) :=
    continuous_ginibreRingAngularLower i
  have hΓ (i : Fin (l+1)) : Continuous (fun y : Fin (l+1) → G ↦ ginibreRingRadialAngularFactor y i) :=
    (hL i).matrix_mul (hY i)
  have hTrace {f : (Fin (l+1) → G) → M} (hf : Measurable f) : Measurable (fun y ↦ (f y).trace) :=
    (continuous_id.matrix_trace : Continuous (Matrix.trace : M → ℂ)).measurable.comp hf
  unfold ginibreCenteredMicroscopicTrace
  dsimp only
  refine (measurable_const.mul (Finset.measurable_sum _ (fun i _ ↦ ?_))).sub measurable_const
  apply Measurable.sub
  · apply hTrace
    unfold ginibreRingRadialShift
    exact ginibreMeasurable_matrix_mul
      (ginibreMeasurable_matrix_mul
        (ginibreMeasurable_matrix_mul measurable_const (ginibreMeasurable_matrix_inv_of_continuous (hL i)))
        measurable_const) (hY i).matrix_conjTranspose.measurable
  · exact (measurable_const (a:=(‖a‖^2:ℝ))).smul (hTrace (ginibreMeasurable_matrix_inv_of_continuous (hΓ i)))

private theorem norm_exp_add_sub_le (a r : ℂ) :
    ‖Complex.exp (a+r)-Complex.exp a‖≤Real.exp a.re*(‖r‖*Real.exp ‖r‖) := by
  rw [Complex.exp_add,← mul_sub_one,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp r 1

set_option maxHeartbeats 3000000 in
theorem lintegral_weighted_microscopic_exponential_error_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω → ℝ) (r : Ω → ℂ) (hu : Measurable u) (hr : Measurable r)
    (A : ℂ) (m : Ω → ℂ) (hM : ∀ x, ‖m x‖≤Real.exp |u x|)
    {h B C D : ℝ} (hh : 0<h) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D)
    (hR : (∫⁻ x, ENNReal.ofReal (‖r x‖^2) ∂μ)≤ENNReal.ofReal (B*h^2))
    (hER : (∫⁻ x, ENNReal.ofReal (Real.exp (4*‖r x‖)) ∂μ)≤ENNReal.ofReal C)
    (hEU : (∫⁻ x, ENNReal.ofReal (Real.exp (4*|u x|)) ∂μ)≤ENNReal.ofReal D) :
    (∫⁻ x, ENNReal.ofReal (‖m x*(Complex.exp (A+r x)-Complex.exp A)‖) ∂μ)≤
      ENNReal.ofReal (Real.exp A.re*(B+C+D)*h) := by
  let f (x : Ω) := ENNReal.ofReal h⁻¹*ENNReal.ofReal (‖r x‖^2)
  let g (x : Ω) := ENNReal.ofReal h*ENNReal.ofReal (Real.exp (4*‖r x‖))
  let j (x : Ω) := ENNReal.ofReal h*ENNReal.ofReal (Real.exp (4*|u x|))
  have hg : Measurable g := measurable_const.mul
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hr.norm.const_mul _)))
  have hj : Measurable j := measurable_const.mul
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((continuous_abs.measurable.comp hu).const_mul _)))
  have hPt (x : Ω) : ‖r x‖*Real.exp (‖r x‖+|u x|)≤
      h⁻¹*‖r x‖^2+h*Real.exp (4*‖r x‖)+h*Real.exp (4*|u x|) := by
    let s := ‖r x‖
    let t := |u x|
    let e := Real.exp (s+t)
    have he : e^2≤Real.exp (4*s)+Real.exp (4*t) := by
      have hsq : e^2=Real.exp (2*s)*Real.exp (2*t) := by
        unfold e
        rw [← Real.exp_add,pow_two,← Real.exp_add]
        congr 1
        ring
      rw [hsq]
      have hs : (Real.exp (2*s))^2=Real.exp (4*s) := by rw [pow_two,← Real.exp_add]; congr 1; ring
      have ht : (Real.exp (2*t))^2=Real.exp (4*t) := by rw [pow_two,← Real.exp_add]; congr 1; ring
      nlinarith only [sq_nonneg (Real.exp (2*s)-Real.exp (2*t)),hs,ht,
        sq_nonneg (Real.exp (2*s)),sq_nonneg (Real.exp (2*t))]
    change s*e≤h⁻¹*s^2+h*Real.exp (4*s)+h*Real.exp (4*t)
    have hDiv : (s*h⁻¹)*e≤(s*h⁻¹)^2+Real.exp (4*s)+Real.exp (4*t) := by
      nlinarith only [he,sq_nonneg (s*h⁻¹-e),sq_nonneg (s*h⁻¹),sq_nonneg e]
    have hMul := mul_le_mul_of_nonneg_right hDiv hh.le
    have hL : (s*h⁻¹)*e*h=s*e := by field_simp
    have hR : ((s*h⁻¹)^2+Real.exp (4*s)+Real.exp (4*t))*h=
        h⁻¹*s^2+h*Real.exp (4*s)+h*Real.exp (4*t) := by field_simp
    rwa [hL,hR] at hMul
  have hs (x : Ω) : ENNReal.ofReal (‖m x*(Complex.exp (A+r x)-Complex.exp A)‖) ≤
      ENNReal.ofReal (Real.exp A.re)*(f x+g x+j x) := by
    unfold f g j
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),← ENNReal.ofReal_mul hh.le,← ENNReal.ofReal_mul hh.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul]
    calc
      _ ≤ Real.exp |u x| *(Real.exp A.re*(‖r x‖*Real.exp ‖r x‖)) :=
        mul_le_mul (hM x) (norm_exp_add_sub_le A (r x)) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp A.re*(‖r x‖*Real.exp (‖r x‖+|u x|)) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPt x) (Real.exp_nonneg _)
  refine (lintegral_mono hs).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ hj,lintegral_add_right _ hg]
  have hfI : (∫⁻ x, f x ∂μ)≤ENNReal.ofReal (B*h) := by
    unfold f
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hR).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
    congr 1
    field_simp
  have hgI : (∫⁻ x, g x ∂μ)≤ENNReal.ofReal (C*h) := by
    unfold g
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm C h,ENNReal.ofReal_mul hh.le]
    exact mul_le_mul' le_rfl hER
  have hjI : (∫⁻ x, j x ∂μ)≤ENNReal.ofReal (D*h) := by
    unfold j
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm D h,ENNReal.ofReal_mul hh.le]
    exact mul_le_mul' le_rfl hEU
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add hfI hgI) hjI)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring

set_option maxHeartbeats 3000000 in
theorem norm_integral_microscopic_mark_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set Ω) (hS : MeasurableSet S) (u : Ω → ℝ) (r : Ω → ℂ)
    (hu : Measurable u) (hr : Measurable r) (A : ℂ) (m mark : Ω → ℂ)
    (hm : Integrable m μ) (hmark : Measurable mark) {J : ℝ} (hJ : ∀ x, ‖mark x‖≤J)
    (hmBound : ∀ x, ‖m x‖≤Real.exp |u x|) (hmOff : ∀ x∉S, m x=0)
    (hEq : mark =ᵐ[μ.restrict S] fun x ↦ Complex.exp (A+r x))
    {h B C D c : ℝ} (hh : 0<h) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D)
    (hR : (∫⁻ x in S, ENNReal.ofReal (‖r x‖^2) ∂μ)≤ENNReal.ofReal (B*h^2))
    (hER : (∫⁻ x in S, ENNReal.ofReal (Real.exp (4*‖r x‖)) ∂μ)≤ENNReal.ofReal C)
    (hEU : (∫⁻ x in S, ENNReal.ofReal (Real.exp (4*|u x|)) ∂μ)≤ENNReal.ofReal D)
    (hmL : (∫ x, ‖m x-1‖ ∂μ)≤c) :
    ‖(∫ x, m x*mark x ∂μ)-Complex.exp A‖≤Real.exp A.re*((B+C+D)*h+c) := by
  let f (x : Ω) := m x*(mark x-Complex.exp A)
  let g (x : Ω) := (m x-1)*Complex.exp A
  let w (x : Ω) := m x*mark x
  have hw : Integrable w μ := hm.mul_bdd hmark.aestronglyMeasurable (ae_of_all _ hJ)
  have hf : Integrable f μ := by
    refine (hw.sub (hm.mul_const (Complex.exp A))).congr (ae_of_all _ fun x ↦ ?_)
    change w x-m x*Complex.exp A=f x
    simp only [w,f,mul_sub]
  have hg : Integrable g μ := (hm.sub (integrable_const 1)).mul_const _
  have hSplit : (∫ x, w x ∂μ)-Complex.exp A=(∫ x, f x ∂μ)+(∫ x, g x ∂μ) := by
    rw [← integral_add hf hg]
    have he (x : Ω) : f x+g x=w x-Complex.exp A := by unfold f g w; ring
    simp_rw [he]
    rw [integral_sub hw (integrable_const _)]
    simp
  have hfBound : (∫ x, ‖f x‖ ∂μ)≤Real.exp A.re*(B+C+D)*h := by
    have hh₀ : 0≤Real.exp A.re*(B+C+D)*h := by positivity
    apply (ENNReal.ofReal_le_ofReal_iff hh₀).mp
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    have he (x : Ω) : ENNReal.ofReal (‖f x‖)=S.indicator (fun y ↦ ENNReal.ofReal (‖f y‖)) x := by
      by_cases hx : x∈S
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        simp only [f,hmOff _ hx,zero_mul,norm_zero,ENNReal.ofReal_zero]
    rw [funext he,lintegral_indicator hS]
    have hEq' : (fun x ↦ ENNReal.ofReal (‖f x‖)) =ᵐ[μ.restrict S]
        fun x ↦ ENNReal.ofReal (‖m x*(Complex.exp (A+r x)-Complex.exp A)‖) := by
      filter_upwards [hEq] with x hx
      dsimp only [f]
      rw [hx]
    rw [lintegral_congr_ae hEq']
    exact lintegral_weighted_microscopic_exponential_error_le (μ.restrict S) u r hu hr
      A m hmBound hh hB hC hD hR hER hEU
  have hgBound : (∫ x, ‖g x‖ ∂μ)≤Real.exp A.re*c := by
    have h (x : Ω) : ‖g x‖=Real.exp A.re*‖m x-1‖ := by
      unfold g
      rw [norm_mul,Complex.norm_exp,mul_comm]
    simp_rw [h,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmL (Real.exp_nonneg _)
  rw [hSplit]
  calc
    _ ≤ ‖∫ x, f x ∂μ‖+‖∫ x, g x ∂μ‖ := norm_add_le _ _
    _ ≤ (∫ x, ‖f x‖ ∂μ)+(∫ x, ‖g x‖ ∂μ) :=
      add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    _ ≤ _ := (add_le_add hfBound hgBound).trans_eq (by ring)

end NHBandPoisson
