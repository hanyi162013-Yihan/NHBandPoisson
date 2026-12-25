module

public import NHBandPoisson.GaussianLipschitzExponentialMoment
public import Mathlib.MeasureTheory.Integral.Pi

/-! The one-dimensional centered exponential bound tensorizes
under the sum-of-absolute-values Lipschitz estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace NHBandPoisson

private def standardGaussianProduct (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)

private instance (n : ℕ) : IsProbabilityMeasure (standardGaussianProduct n) := by
  unfold standardGaussianProduct
  infer_instance

private theorem measurePreserving_gaussianCons (n : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons p.1 p.2)
      ((gaussianReal 0 1).prod (standardGaussianProduct n)) (standardGaussianProduct (n+1)) := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ gaussianReal 0 1) 0).symm E
  change MeasurePreserving (⇑E.symm) ((gaussianReal 0 1).prod (standardGaussianProduct n))
    (standardGaussianProduct (n+1)) at h
  have he (p : ℝ × (Fin n → ℝ)) : E.symm p = Fin.cons p.1 p.2 := by
    simp only [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero']
    rfl
  exact (funext he) ▸ h

set_option maxHeartbeats 10000000 in
theorem integral_exp_centered_gaussian_product_lipschitz_le (n : ℕ) {M K t : ℝ} (hK : 0 ≤ K)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hLip : ∀ x y, |f x-f y| ≤ K*∑ i, |x i-y i|) :
    let μ := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
    (∫ x, Real.exp (t*(f x-∫ y, f y ∂μ)) ∂μ) ≤ Real.exp ((n:ℝ)*t^2*K^2) := by
  change (∫ x, Real.exp (t*(f x-∫ y, f y ∂standardGaussianProduct n)) ∂standardGaussianProduct n) ≤ _
  induction n with
  | zero =>
    let u : Fin 0 → ℝ := fun _ ↦ 0
    have he : f = fun _ ↦ f u := funext fun y ↦ congrArg f (Subsingleton.elim y u)
    let b := f u
    rw [show f = fun _ ↦ b from he]
    simp only [sub_self,mul_zero,Real.exp_zero,integral_const,measureReal_def,measure_univ,
      ENNReal.toReal_one,one_smul,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    let μ := gaussianReal 0 1
    let ν := standardGaussianProduct n
    let ω := standardGaussianProduct (n+1)
    let C (p : ℝ × (Fin n → ℝ)) : Fin (n+1) → ℝ := Fin.cons p.1 p.2
    let F (p : ℝ × (Fin n → ℝ)) := f (C p)
    let g (x : Fin n → ℝ) := ∫ a, F (a,x) ∂μ
    let m := ∫ x, f x ∂ω
    have hC : MeasurePreserving C (μ.prod ν) ω := measurePreserving_gaussianCons n
    have hF : Measurable F := hf.comp hC.measurable
    have hFn (x : Fin n → ℝ) : Measurable (fun a ↦ F (a,x)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have hFi : Integrable F (μ.prod ν) := integrable_of_measurable_abs_le hF (fun p ↦ hM (C p))
    have hG : Measurable g := (hF.stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable
    have hG₀ (x : Fin n → ℝ) : |g x| ≤ M := by
      rw [← Real.norm_eq_abs]
      have h : ∀ᵐ a ∂μ, ‖F (a,x)‖ ≤ M := ae_of_all μ fun a ↦ by
        simpa only [Real.norm_eq_abs] using hM (C (a,x))
      simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
        norm_integral_le_of_norm_le_const h
    have hGDiff (x y : Fin n → ℝ) : |g x-g y| ≤ K*∑ i, |x i-y i| := by
      have hX (x : Fin n → ℝ) : Integrable (fun a ↦ F (a,x)) μ :=
        integrable_of_measurable_abs_le (hFn x) (fun a ↦ hM (C (a,x)))
      unfold g
      rw [← integral_sub (hX x) (hX y),← Real.norm_eq_abs]
      have h : ∀ᵐ a ∂μ, ‖F (a,x)-F (a,y)‖ ≤ K*∑ i, |x i-y i| := by
        refine ae_of_all _ fun a ↦ ?_
        have h := hLip (C (a,x)) (C (a,y))
        simpa only [Real.norm_eq_abs,C,F,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
          sub_self,abs_zero,zero_add] using h
      simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
        norm_integral_le_of_norm_le_const h
    have hmean : m = ∫ x, g x ∂ν := by
      unfold m
      rw [← hC.map_eq,integral_map hC.measurable.aemeasurable hf.aestronglyMeasurable]
      exact integral_prod_symm F hFi
    have hSlice (x : Fin n → ℝ) :
        (∫ a, Real.exp (t*(F (a,x)-g x)) ∂μ) ≤ Real.exp (t^2*K^2) := by
      apply integral_exp_centered_gaussian_lipschitz_le (hFn x) (fun a ↦ hM (C (a,x))) hK
      intro a b
      have h := hLip (C (a,x)) (C (b,x))
      simpa only [F,C,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sub_self,abs_zero,
        Finset.sum_const_zero,add_zero] using h
    let Y (p : ℝ × (Fin n → ℝ)) := Real.exp (t*(F p-m))
    let Z (x : Fin n → ℝ) := Real.exp (t*(g x-m))
    have hYi : Integrable Y (μ.prod ν) :=
      integrable_exp_of_measurable_abs_le ((hF.sub_const m).const_mul t) fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hM (C p)) le_rfl)) (abs_nonneg _)
    have hZi : Integrable Z ν :=
      integrable_exp_of_measurable_abs_le ((hG.sub_const m).const_mul t) fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hG₀ x) le_rfl)) (abs_nonneg _)
    have hY (x : Fin n → ℝ) : (∫ a, Y (a,x) ∂μ) ≤ Real.exp (t^2*K^2)*Z x := by
      have he (a : ℝ) : Y (a,x) = Z x*Real.exp (t*(F (a,x)-g x)) := by
        unfold Y Z
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [he,integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hSlice x) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
    change (∫ x, Real.exp (t*(f x-m)) ∂ω) ≤ _
    have hYexp : Measurable (fun x ↦ Real.exp (t*(f x-m))) := ((hf.sub_const m).const_mul t).exp
    rw [← hC.map_eq,integral_map hC.measurable.aemeasurable hYexp.aestronglyMeasurable,
      show (fun p ↦ Real.exp (t*(f (C p)-m))) = Y from rfl,integral_prod_symm Y hYi]
    calc
      _ ≤ ∫ x, Real.exp (t^2*K^2)*Z x ∂ν :=
        integral_mono hYi.integral_prod_right (hZi.const_mul _) hY
      _ = Real.exp (t^2*K^2)*∫ x,Z x ∂ν := integral_const_mul _ _
      _ ≤ Real.exp (t^2*K^2)*Real.exp ((n:ℝ)*t^2*K^2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        unfold Z
        rw [hmean]
        exact ih hG hG₀ hGDiff
      _ = _ := by rw [← Real.exp_add,Nat.cast_succ]; congr 1; ring

end NHBandPoisson
