module

public import NHBandPoisson.GaussianRadial
public import Mathlib.Probability.Independence.Integration

/-! Coordinate tails for normalized independent circular Gaussian vectors. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem expMeasure_Ioi_of_nonneg {rate t : ℝ} (hr : 0 < rate) (ht : 0 ≤ t) :
    expMeasure rate (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(rate * t))) := by
  change (volume.withDensity (exponentialPDF rate)) (Set.Ioi t) = _
  rw [withDensity_apply _ measurableSet_Ioi]
  calc
    _ = ∫⁻ x in Set.Ioi t, ENNReal.ofReal (rate * Real.exp ((-rate) * x)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [exponentialPDF_of_nonneg (ht.trans (le_of_lt hx)), neg_mul]
    _ = ENNReal.ofReal (∫ x in Set.Ioi t, rate * Real.exp ((-rate) * x)) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) t).const_mul rate
      · exact ae_of_all _ fun _ ↦ by positivity
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
      congr 1
      rw [neg_mul, div_neg, neg_div, neg_neg, mul_div_cancel₀ _ hr.ne']

private theorem ae_nonneg_expMeasure (rate : ℝ) :
    ∀ᵐ x ∂expMeasure rate, 0 ≤ x := by
  rw [ae_iff]
  rw [show {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 by ext x; exact not_le]
  change (volume.withDensity (exponentialPDF rate)) (Set.Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

private theorem lintegral_exp_neg_mul_expMeasure {rate a : ℝ} (hr : 0 < rate) (ha : 0 ≤ a) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x))) ∂expMeasure rate) =
      ENNReal.ofReal (rate / (rate + a)) := by
  have hp (b : ℝ) : Measurable (exponentialPDF b) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal b)
  have hE : Continuous (fun x : ℝ ↦ Real.exp (-(a * x))) := by fun_prop
  change (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x))) ∂volume.withDensity (exponentialPDF rate)) = _
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-(a * x)))) :=
    ENNReal.measurable_ofReal.comp hE.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ (hp _) hm]
  have hr' : 0 < rate + a := by positivity
  calc
    _ = ∫⁻ x, ENNReal.ofReal (rate / (rate + a)) * exponentialPDF (rate + a) x := by
      apply lintegral_congr
      intro x
      simp only [Pi.mul_apply]
      rcases le_or_gt 0 x with hx | hx
      · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have he : -(rate * x) + -(a * x) = -((rate + a) * x) := by ring
        rw [mul_assoc, ← Real.exp_add, he, ← mul_assoc, div_mul_cancel₀ _ hr'.ne']
      · rw [exponentialPDF_of_neg hx, exponentialPDF_of_neg hx, zero_mul, mul_zero]
    _ = _ := by
      rw [lintegral_const_mul _ (hp _), lintegral_exponentialPDF_eq_one hr', mul_one]

private theorem expPi_coordinate_share {n : ℕ} (j : Fin (n + 1)) {rate h : ℝ}
    (hr : 0 < rate) (hh : 0 ≤ h) (hh₁ : h < 1) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure rate))
      {x : Fin (n + 1) → ℝ | h * (∑ i, x i) < x j} = ENNReal.ofReal ((1 - h) ^ n) := by
  let ν := expMeasure rate
  let : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hr
  let a := h / (1 - h)
  have hd : 0 < 1 - h := sub_pos.mpr hh₁
  have ha : 0 ≤ a := div_nonneg hh hd.le
  let S : Set (ℝ × (Fin n → ℝ)) := {p | a * (∑ i, p.2 i) < p.1}
  have hS : MeasurableSet S := by
    apply measurableSet_lt
    all_goals fun_prop
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) j
  have hpre : e ⁻¹' S = {x : Fin (n + 1) → ℝ | h * (∑ i, x i) < x j} := by
    ext x
    change a * (∑ i, x (j.succAbove i)) < x j ↔ h * (∑ i, x i) < x j
    rw [j.sum_univ_succAbove, show a * (∑ i, x (j.succAbove i)) =
      (h * (∑ i, x (j.succAbove i))) / (1 - h) by unfold a; ring, div_lt_iff₀ hd]
    constructor <;> intro hx <;> linarith only [hx]
  change (Measure.pi (fun _ : Fin (n + 1) ↦ ν)) _ = _
  rw [← hpre, ← Measure.map_apply e.measurable hS, he.map_eq, Measure.prod_apply_symm hS]
  have hn : ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ : Fin n ↦ ν), ∀ i, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae
      (ae_nonneg_expMeasure rate)
  let f (x : ℝ) := ENNReal.ofReal (Real.exp (-((rate * a) * x)))
  have hf : Measurable f := by unfold f; fun_prop
  calc
    _ = ∫⁻ x : Fin n → ℝ, ∏ i, f (x i) ∂Measure.pi (fun _ : Fin n ↦ ν) := by
      apply lintegral_congr_ae
      filter_upwards [hn] with x hx
      change ν (Set.Ioi (a * ∑ i, x i)) = _
      rw [expMeasure_Ioi_of_nonneg hr (mul_nonneg ha (Finset.sum_nonneg fun i _ ↦ hx i)),
        ← mul_assoc, ← neg_mul, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      unfold f
      rw [neg_mul]
    _ = ∏ _i : Fin n, ∫⁻ x, f x ∂ν := by
      have hI := iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ ↦ f)
        (fun _ ↦ hf.aemeasurable)
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hI
        (fun i ↦ hf.comp (measurable_pi_apply i))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).lintegral_comp hf
    _ = _ := by
      have heq : rate / (rate + rate * a) = 1 - h := by
        unfold a
        field_simp [hd.ne', hr.ne']
        ring
      simp only [f, ν, lintegral_exp_neg_mul_expMeasure hr (mul_nonneg hr.le ha), heq,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hd.le]

/-- Exact squared-coordinate share tail for independent circular Gaussian entries. -/
theorem circularGaussianPi_coordinate_share {σ : ℝ≥0} {n : ℕ} (j : Fin (n + 1))
    {h : ℝ} (hσ : 0 < σ) (hh : 0 ≤ h) (hh₁ : h < 1) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian σ))
      {x : Fin (n + 1) → ℂ | h * (∑ i, ‖x i‖ ^ 2) < ‖x j‖ ^ 2} =
      ENNReal.ofReal ((1 - h) ^ n) := by
  let Q (x : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℝ := ‖x i‖ ^ 2
  let S : Set (Fin (n + 1) → ℝ) := {x | h * (∑ i, x i) < x j}
  have hS : MeasurableSet S := by
    apply measurableSet_lt
    all_goals fun_prop
  have hm : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := ((continuous_norm (E := ℂ)).pow 2).measurable
  have hQ : Measurable Q := .of_eval fun i ↦ hm.comp (measurable_pi_apply i)
  let (_ : Fin (n + 1)) : IsProbabilityMeasure ((circularGaussian σ).map (fun z : ℂ ↦ ‖z‖ ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin (n + 1) ↦ circularGaussian σ)
    (f := fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ hm.aemeasurable)
  change (Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian σ)) (Q ⁻¹' S) = _
  rw [← Measure.map_apply hQ hS, hmap]
  simp_rw [circularGaussian_map_norm_sq hσ]
  exact expPi_coordinate_share j (by positivity : 0 < (2 * (σ : ℝ))⁻¹) hh hh₁

end NHBandPoisson
