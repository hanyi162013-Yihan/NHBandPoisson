module

public import NHBandPoisson.UnitExponentialLogRatio
public import Mathlib.MeasureTheory.Integral.Pi

/-! The difference of two coordinates of a normalized exponential
vector has a closed one-sided tail even with additional independent coordinates. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem measure_unitExpProd_offset_ratio_tail {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ((expMeasure 1).prod (expMeasure 1)) {p : ℝ × ℝ | s + a * p.2 < p.1} =
      ENNReal.ofReal (Real.exp (-s) * (1 + a)⁻¹) := by
  let μ := expMeasure 1
  let E := {p : ℝ × ℝ | s + a * p.2 < p.1}
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_const.add (measurable_snd.const_mul a)) measurable_fst
  have hSlice (y : ℝ) : (fun x : ℝ ↦ (x, y)) ⁻¹' E = Ioi (s + a * y) := rfl
  have hSliceLaw : (fun y : ℝ ↦ μ (Ioi (s + a * y))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (Real.exp (-s) * Real.exp (-(a * y))) := by
    filter_upwards [ae_unitExp_nonneg] with y hy
    rw [← ofReal_measureReal (measure_ne_top _ _), real_unitExp_Ioi (add_nonneg hs (mul_nonneg ha hy)),
      neg_add, Real.exp_add]
  have hInt := (integrable_unitExp_exp_neg_mul ha).const_mul (Real.exp (-s))
  change μ.prod μ E = _
  rw [Measure.prod_apply_symm hE]
  simp_rw [hSlice]
  rw [lintegral_congr_ae hSliceLaw,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_unitExp_exp_neg_mul ha]

theorem integral_unitExp_exp_neg_mul_sum {I : Type*} [Fintype I] {b : ℝ} (hb : 0 ≤ b) :
    (∫ x : I → ℝ, Real.exp (-(b * ∑ i, x i)) ∂Measure.pi (fun _ : I ↦ expMeasure 1)) =
      ((1 + b)⁻¹) ^ Fintype.card I := by
  have h (x : I → ℝ) :
      Real.exp (-(b * ∑ i, x i)) = ∏ i, Real.exp (-(b * x i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [h]
  calc
    _ = (∫ x : ℝ, Real.exp (-(b * x)) ∂expMeasure 1) ^ Fintype.card I :=
      integral_fintype_prod_eq_pow (ι := I) (μ := expMeasure 1) (fun x : ℝ ↦ Real.exp (-(b * x)))
    _ = _ := by rw [integral_unitExp_exp_neg_mul hb]

theorem ae_unitExpPi_sum_nonneg {I : Type*} [Fintype I] :
    ∀ᵐ x ∂Measure.pi (fun _ : I ↦ expMeasure 1), 0 ≤ ∑ i, x i := by
  have h : ∀ᵐ x ∂Measure.pi (fun _ : I ↦ expMeasure 1), ∀ i, 0 ≤ x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (μ := fun _ : I ↦ expMeasure 1) i).quasiMeasurePreserving.ae
      ae_unitExp_nonneg
  exact h.mono fun _ hx ↦ Finset.sum_nonneg fun i _ ↦ hx i

theorem integrable_unitExp_exp_neg_mul_sum {I : Type*} [Fintype I] {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun x : I → ℝ ↦ Real.exp (-(b * ∑ i, x i))) (Measure.pi (fun _ : I ↦ expMeasure 1)) := by
  have hM : Measurable (fun x : I → ℝ ↦ Real.exp (-(b * ∑ i, x i))) :=
    ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).const_mul b).neg.exp
  refine (integrable_const (1 : ℝ)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_unitExpPi_sum_nonneg (I := I)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hb hx)

set_option maxHeartbeats 3500000 in
theorem measure_unitExpPair_with_exterior_tail {I : Type*} [Fintype I] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (((expMeasure 1).prod (expMeasure 1)).prod (Measure.pi (fun _ : I ↦ expMeasure 1)))
      {p : (ℝ × ℝ) × (I → ℝ) | b * (∑ i, p.2 i) + a * p.1.2 < p.1.1} =
        ENNReal.ofReal ((1 + a)⁻¹ * ((1 + b)⁻¹) ^ Fintype.card I) := by
  let μ := (expMeasure 1).prod (expMeasure 1)
  let ν := Measure.pi (fun _ : I ↦ expMeasure 1)
  let E := {p : (ℝ × ℝ) × (I → ℝ) | b * (∑ i, p.2 i) + a * p.1.2 < p.1.1}
  have hE : MeasurableSet E := measurableSet_lt
    (((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd).const_mul b).add
      ((measurable_snd.comp measurable_fst).const_mul a)) (measurable_fst.comp measurable_fst)
  have hSlice (x : I → ℝ) : (fun p : ℝ × ℝ ↦ (p, x)) ⁻¹' E =
      {p : ℝ × ℝ | b * (∑ i, x i) + a * p.2 < p.1} := rfl
  have hSliceLaw : (fun x : I → ℝ ↦ μ {p : ℝ × ℝ | b * (∑ i, x i) + a * p.2 < p.1}) =ᵐ[ν]
      fun x ↦ ENNReal.ofReal ((1 + a)⁻¹ * Real.exp (-(b * ∑ i, x i))) := by
    filter_upwards [ae_unitExpPi_sum_nonneg (I := I)] with x hx
    simpa only [mul_comm] using measure_unitExpProd_offset_ratio_tail ha (mul_nonneg hb hx)
  have hInt := (integrable_unitExp_exp_neg_mul_sum (I := I) hb).const_mul ((1 + a)⁻¹)
  change μ.prod ν E = _
  rw [Measure.prod_apply_symm hE]
  simp_rw [hSlice]
  rw [lintegral_congr_ae hSliceLaw,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_unitExp_exp_neg_mul_sum hb]

set_option maxHeartbeats 3500000 in
theorem measure_unitExpPair_normalizedDifference_tail {I : Type*} [Fintype I] {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) :
    (((expMeasure 1).prod (expMeasure 1)).prod (Measure.pi (fun _ : I ↦ expMeasure 1)))
      {p : (ℝ × ℝ) × (I → ℝ) | t < (p.1.1 - p.1.2) / (p.1.1 + p.1.2 + ∑ i, p.2 i)} =
        ENNReal.ofReal ((1 - t) ^ (Fintype.card I + 1) / 2) := by
  let μ := (expMeasure 1).prod (expMeasure 1)
  let ν := Measure.pi (fun _ : I ↦ expMeasure 1)
  let a := (1 + t) / (1 - t)
  let b := t / (1 - t)
  have ht₀ : 0 < 1 - t := sub_pos.mpr ht'
  have ha : 0 ≤ a := div_nonneg (by positivity) ht₀.le
  have hb : 0 ≤ b := div_nonneg ht ht₀.le
  have hFirst : ∀ᵐ p ∂μ, 0 < p.1 :=
    (measurePreserving_fst (μ := expMeasure 1) (ν := expMeasure 1)).quasiMeasurePreserving.ae ae_unitExp_pos
  have hSecond : ∀ᵐ p ∂μ, 0 ≤ p.2 :=
    (measurePreserving_snd (μ := expMeasure 1) (ν := expMeasure 1)).quasiMeasurePreserving.ae ae_unitExp_nonneg
  have hEq : {p : (ℝ × ℝ) × (I → ℝ) | t < (p.1.1 - p.1.2) / (p.1.1 + p.1.2 + ∑ i, p.2 i)} =ᵐ[μ.prod ν]
      {p : (ℝ × ℝ) × (I → ℝ) | b * (∑ i, p.2 i) + a * p.1.2 < p.1.1} := by
    have hF := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (hFirst.and hSecond)
    have hS := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (ae_unitExpPi_sum_nonneg (I := I))
    filter_upwards [hF, hS] with p hp hsum
    apply propext
    change t < (p.1.1 - p.1.2) / (p.1.1 + p.1.2 + ∑ i, p.2 i) ↔
      b * (∑ i, p.2 i) + a * p.1.2 < p.1.1
    rw [lt_div_iff₀ (by linarith [hp.1, hp.2] : 0 < p.1.1 + p.1.2 + ∑ i, p.2 i)]
    unfold a b
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ ht₀]
    constructor <;> intro h <;> linarith
  change μ.prod ν _ = _
  rw [measure_congr hEq, measure_unitExpPair_with_exterior_tail ha hb]
  have hA : (1 + a)⁻¹ = (1 - t) / 2 := by unfold a; field_simp; ring
  have hB : (1 + b)⁻¹ = 1 - t := by unfold b; field_simp; ring
  rw [hA, hB, pow_succ]
  congr 1
  ring

end NHBandPoisson
