module

public import NHBandPoisson.UnitExponentialMoments
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The difference of the logarithms of two independent unit
exponentials has the symmetric logistic tail. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem ae_unitExp_pos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have h0 : ∀ᵐ x : ℝ ∂expMeasure 1, x ≠ 0 := by
    change ∀ᵐ x : ℝ ∂(volume : Measure ℝ).withDensity (exponentialPDF 1), x ≠ 0
    have hVol : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    exact (withDensity_absolutelyContinuous _ _).ae_le hVol
  filter_upwards [ae_unitExp_nonneg, h0] with x hx hn
  exact lt_of_le_of_ne hx (Ne.symm hn)

theorem integrable_unitExp_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x : ℝ ↦ Real.exp (-(a * x))) (expMeasure 1) := by
  have hMeas : Measurable (fun x : ℝ ↦ Real.exp (-(a * x))) :=
    ((measurable_id.const_mul a).neg).exp
  refine (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_unitExp_nonneg] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_zero, Real.exp_le_exp]
  exact neg_nonpos.mpr (mul_nonneg ha hx)

theorem integral_unitExp_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ, Real.exp (-(a * x)) ∂expMeasure 1) = (1 + a)⁻¹ := by
  let b := -(1 + a)
  have hb : b < 0 := by dsimp [b]; linarith
  have hPDF : Measurable (exponentialPDF 1) := ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hTop : ∀ᵐ x : ℝ ∂volume, exponentialPDF 1 x < ⊤ := ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top
  change (∫ x, Real.exp (-(a * x)) ∂(volume : Measure ℝ).withDensity (exponentialPDF 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hPDF hTop]
  have hE : (fun x : ℝ ↦ (exponentialPDF 1 x).toReal • Real.exp (-(a * x))) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (b * x)) := by
    have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    by_cases h : 0 < x
    · have hSet : x ∈ Ioi (0 : ℝ) := h
      rw [indicator_of_mem hSet, exponentialPDF_of_nonneg h.le, one_mul,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
      congr 1
      dsimp [b]
      ring
    · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt h) hx
      have hnSet : x ∉ Ioi (0 : ℝ) := h
      rw [indicator_of_notMem hnSet, exponentialPDF_of_neg hn, ENNReal.toReal_zero, zero_smul]
  rw [integral_congr_ae hE, integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi hb]
  simp only [mul_zero, Real.exp_zero, b, neg_div_neg_eq, one_div]

theorem measure_unitExpProd_ratio_tail {a : ℝ} (ha : 0 ≤ a) :
    ((expMeasure 1).prod (expMeasure 1)) {p : ℝ × ℝ | a * p.2 < p.1} =
      ENNReal.ofReal ((1 + a)⁻¹) := by
  let μ := expMeasure 1
  let E := {p : ℝ × ℝ | a * p.2 < p.1}
  have hE : MeasurableSet E := measurableSet_lt (measurable_snd.const_mul _) measurable_fst
  have hSlice (y : ℝ) : (fun x : ℝ ↦ (x, y)) ⁻¹' E = Ioi (a * y) := rfl
  have hSliceLaw : (fun y : ℝ ↦ μ (Ioi (a * y))) =ᵐ[μ] fun y ↦ ENNReal.ofReal (Real.exp (-(a * y))) := by
    filter_upwards [ae_unitExp_nonneg] with y hy
    rw [← ofReal_measureReal (measure_ne_top _ _), real_unitExp_Ioi (mul_nonneg ha hy)]
  change μ.prod μ E = _
  rw [Measure.prod_apply_symm hE]
  simp_rw [hSlice]
  rw [lintegral_congr_ae hSliceLaw, ← ofReal_integral_eq_lintegral_ofReal (integrable_unitExp_exp_neg_mul ha)
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _), integral_unitExp_exp_neg_mul ha]

def unitExpLogDifference (p : ℝ × ℝ) : ℝ :=
  Real.log p.1 - Real.log p.2

theorem measurable_unitExpLogDifference : Measurable unitExpLogDifference :=
  (Real.measurable_log.comp measurable_fst).sub (Real.measurable_log.comp measurable_snd)

theorem measure_unitExpProd_logDifference_tail (t : ℝ) :
    ((expMeasure 1).prod (expMeasure 1)) {p | t < unitExpLogDifference p} =
      ENNReal.ofReal ((1 + Real.exp t)⁻¹) := by
  let μ := expMeasure 1
  have hF : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (μ.prod μ) μ := measurePreserving_fst
  have hS : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (μ.prod μ) μ := measurePreserving_snd
  have hTail : {p | t < unitExpLogDifference p} =ᵐ[μ.prod μ] {p : ℝ × ℝ | Real.exp t * p.2 < p.1} := by
    filter_upwards [hF.quasiMeasurePreserving.ae ae_unitExp_pos, hS.quasiMeasurePreserving.ae ae_unitExp_pos]
      with p h₁ h₂
    apply propext
    change t < Real.log p.1 - Real.log p.2 ↔ Real.exp t * p.2 < p.1
    rw [← Real.log_div (ne_of_gt h₁) (ne_of_gt h₂), Real.lt_log_iff_exp_lt (div_pos h₁ h₂), lt_div_iff₀ h₂]
  rw [measure_congr hTail]
  exact measure_unitExpProd_ratio_tail (Real.exp_nonneg t)

theorem measure_unitExpProd_abs_logDifference_tail {t : ℝ} (ht : 0 ≤ t) :
    ((expMeasure 1).prod (expMeasure 1)) {p | t < |unitExpLogDifference p|} =
      ENNReal.ofReal (2 / (1 + Real.exp t)) := by
  let μ := expMeasure 1
  let E := {p | t < unitExpLogDifference p}
  let F := {p | t < -(unitExpLogDifference p)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_unitExpLogDifference
  have hF : MeasurableSet F := measurableSet_lt measurable_const measurable_unitExpLogDifference.neg
  have hSwap : Prod.swap ⁻¹' E = F := by
    ext p
    change t < Real.log p.2 - Real.log p.1 ↔ t < -(Real.log p.1 - Real.log p.2)
    rw [neg_sub]
  have hSF : μ.prod μ F = μ.prod μ E := by
    rw [← hSwap, ← Measure.map_apply measurable_swap hE, Measure.prod_swap]
  have hDisj : Disjoint E F := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    change t < unitExpLogDifference p at hp
    change t < -unitExpLogDifference p at hq
    linarith
  have hU : {p | t < |unitExpLogDifference p|} = E ∪ F := by
    ext p
    change t < |unitExpLogDifference p| ↔ t < unitExpLogDifference p ∨ t < -unitExpLogDifference p
    rw [abs_eq_max_neg, lt_max_iff]
  rw [hU, measure_union hDisj hF, hSF, show μ.prod μ E = _ from measure_unitExpProd_logDifference_tail t,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NHBandPoisson
