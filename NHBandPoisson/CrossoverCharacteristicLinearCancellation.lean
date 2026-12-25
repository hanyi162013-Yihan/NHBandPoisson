module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A centered mark orthogonal to the linear part of an observation
has a smaller characteristic covariance with that observation. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

private theorem norm_exp_imaginary_sub_linear_le (a : ℝ) :
    ‖Complex.exp (Complex.I*(a:ℂ))-1-Complex.I*(a:ℂ)‖≤3*a^2 := by
  have hN : ‖Complex.I*(a:ℂ)‖=|a| := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : |a|≤1
  · have H := Complex.norm_exp_sub_one_sub_id_le (hN.trans_le h)
    rw [hN,sq_abs] at H
    nlinarith
  · have h₁ : 1≤|a| := (lt_of_not_ge h).le
    have h₂ : |a|≤a^2 := by nlinarith only [sq_abs a,h₁,mul_nonneg (sub_nonneg.mpr h₁) (abs_nonneg a)]
    have H := norm_sub_le (Complex.exp (Complex.I*(a:ℂ))-1) (Complex.I*(a:ℂ))
    exact H.trans ((add_le_add Real.norm_exp_I_mul_ofReal_sub_one_le hN.le).trans
      (by rw [Real.norm_eq_abs]; linarith only [h₂,sq_nonneg a]))

private theorem norm_exp_imaginary_sub_one_le_two (a : ℝ) :
    ‖Complex.exp (Complex.I*(a:ℂ))-1‖≤2 := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [Complex.norm_exp_I_mul_ofReal,norm_one]
  norm_num

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 8500000 in
theorem norm_integral_characteristic_smul_sub_product_le_of_linear
    (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X→ℝ) (V Y : X→E) (v : E)
    (ha : Integrable a μ) (ha₂ : Integrable (fun x ↦ (a x)^2) μ)
    (hV : Integrable V μ) (hY : Integrable Y μ)
    (hError : Integrable (fun x ↦ |a x| *‖V x-v-Y x‖) μ)
    (hSecond : Integrable (fun x ↦ 3*(a x)^2*‖Y x‖) μ)
    (hLinear : Integrable (fun x ↦ (Complex.I*(a x:ℂ)) • Y x) μ)
    (ha₀ : ∫ x,a x ∂μ=0) (hY₀ : ∫ x,(Complex.I*(a x:ℂ)) • Y x ∂μ=0) :
    let c (x : X) := Complex.exp (Complex.I*(a x:ℂ))
    ‖(∫ x,c x • V x ∂μ)-(∫ x,c x ∂μ) • (∫ x,V x ∂μ)‖ ≤
      (∫ x,|a x| *‖V x-v-Y x‖ ∂μ) +
      (∫ x,3*(a x)^2*‖Y x‖ ∂μ) +
      (∫ x,3*(a x)^2 ∂μ)*(∫ x,‖V x-v‖ ∂μ) := by
  intro c
  let p (x : X) := c x-1
  let q (x : X) := Complex.I*(a x:ℂ)
  let d (x : X) := V x-v
  let e (x : X) := d x-Y x
  have hqC : Integrable (fun x ↦ (a x:ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp ha
  have hq : Integrable q μ := hqC.const_mul _
  have hcm : AEStronglyMeasurable c μ := Complex.continuous_exp.comp_aestronglyMeasurable
    hq.aestronglyMeasurable
  have hc₁ (x : X) : ‖c x‖=1 := Complex.norm_exp_I_mul_ofReal _
  have hc : Integrable c μ :=
    (integrable_const (1:ℝ)).mono' hcm (ae_of_all _ fun x ↦ (hc₁ x).le)
  have hp : Integrable p μ := hc.sub (integrable_const _)
  have hq₀ : ∫ x,q x ∂μ=0 := by
    change (∫ x,Complex.I*(a x:ℂ) ∂μ)=0
    rw [integral_const_mul]
    change Complex.I*(∫ x,Complex.ofRealCLM (a x) ∂μ)=0
    rw [Complex.ofRealCLM.integral_comp_comm ha,ha₀,map_zero,mul_zero]
  have hd : Integrable d μ := hV.sub (integrable_const _)
  have he : Integrable e μ := hd.sub hY
  have hp₂ (x : X) : ‖p x‖≤2 := norm_exp_imaginary_sub_one_le_two _
  have hp₁ (x : X) : ‖p x‖≤|a x| := Real.norm_exp_I_mul_ofReal_sub_one_le
  have hpq (x : X) : ‖p x-q x‖≤3*(a x)^2 := norm_exp_imaginary_sub_linear_le _
  have hcv : Integrable (fun x ↦ c x • V x) μ :=
    hV.bdd_smul 1 hcm (ae_of_all _ fun x ↦ (hc₁ x).le)
  have hcd : Integrable (fun x ↦ c x • d x) μ :=
    hd.bdd_smul 1 hcm (ae_of_all _ fun x ↦ (hc₁ x).le)
  have hpe : Integrable (fun x ↦ p x • e x) μ :=
    he.bdd_smul 2 hp.aestronglyMeasurable (ae_of_all _ hp₂)
  have hpqY : Integrable (fun x ↦ (p x-q x) • Y x) μ := by
    apply hSecond.mono' ((hp.sub hq).aestronglyMeasurable.smul hY.aestronglyMeasurable)
    exact ae_of_all _ fun x ↦ by
      change ‖(p x-q x) • Y x‖≤_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hpq x) (norm_nonneg _)
  have hCov :
      (∫ x,c x • V x ∂μ)-(∫ x,c x ∂μ) • (∫ x,V x ∂μ) =
      (∫ x,p x • d x ∂μ)-(∫ x,p x ∂μ) • (∫ x,d x ∂μ) := by
    have hpInt : (∫ x,p x ∂μ)=(∫ x,c x ∂μ)-1 := by
      change (∫ x,c x-1 ∂μ)=_
      rw [integral_sub hc (integrable_const _),integral_const,probReal_univ,one_smul]
    have hdInt : (∫ x,d x ∂μ)=(∫ x,V x ∂μ)-v := by
      change (∫ x,V x-v ∂μ)=_
      rw [integral_sub hV (integrable_const _),integral_const,probReal_univ,one_smul]
    have hcdInt : (∫ x,c x • d x ∂μ)=(∫ x,c x • V x ∂μ)-(∫ x,c x ∂μ) • v := by
      simp only [d,smul_sub]
      have hcConst : Integrable (fun x ↦ c x • v) μ := hc.smul_const _
      rw [integral_sub hcv hcConst,integral_smul_const]
    have hpdInt : (∫ x,p x • d x ∂μ)=(∫ x,c x • d x ∂μ)-(∫ x,d x ∂μ) := by
      simp only [p,sub_smul,one_smul]
      rw [integral_sub hcd hd]
    rw [hpdInt,hcdInt,hpInt,hdInt,sub_smul,one_smul,smul_sub]
    abel
  have hCross : (∫ x,p x • d x ∂μ)=(∫ x,p x • e x ∂μ)+(∫ x,(p x-q x) • Y x ∂μ) := by
    calc
      _ = ∫ x,(p x • e x+(p x-q x) • Y x)+q x • Y x ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x ↦ by simp only [e,smul_sub,sub_smul]; abel
      _ = _ := by
        have hSum : Integrable (fun x ↦ p x • e x+(p x-q x) • Y x) μ := hpe.add hpqY
        have hLin : Integrable (fun x ↦ q x • Y x) μ := hLinear
        rw [integral_add hSum hLin,integral_add hpe hpqY]
        exact add_eq_left.mpr hY₀
  have hMean : ‖∫ x,p x ∂μ‖≤∫ x,3*(a x)^2 ∂μ := by
    have hEq : (∫ x,p x-q x ∂μ)=(∫ x,p x ∂μ) := by rw [integral_sub hp hq,hq₀,sub_zero]
    rw [← hEq]
    exact norm_integral_le_of_norm_le (ha₂.const_mul 3) (ae_of_all _ hpq)
  have hErrorInt : ‖∫ x,p x • e x ∂μ‖≤∫ x,|a x| *‖V x-v-Y x‖ ∂μ := by
    refine norm_integral_le_of_norm_le hError (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hp₁ x) (norm_nonneg _)
  have hSecondInt : ‖∫ x,(p x-q x) • Y x ∂μ‖≤∫ x,3*(a x)^2*‖Y x‖ ∂μ := by
    refine norm_integral_le_of_norm_le hSecond (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hpq x) (norm_nonneg _)
  rw [hCov,hCross]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hErrorInt hSecondInt)) ?_)
  rw [norm_smul]
  exact mul_le_mul hMean (norm_integral_le_integral_norm d) (norm_nonneg _)
    (norm_nonneg _ |>.trans hMean)

end NHBandPoisson
