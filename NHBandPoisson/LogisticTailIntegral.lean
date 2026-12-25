module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The logistic survival integral is computed by expanding a positive
geometric series and separating its even terms. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem integral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, t * Real.exp (-(a * t))) = (a ^ 2)⁻¹ := by
  have hΓ : Real.Gamma (2 : ℝ) = 1 := by norm_num
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, hΓ, mul_one, one_div, inv_pow] using
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha

theorem integrableOn_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(a * t))) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [integral_Ioi_mul_exp_neg_mul ha]; positivity)

theorem hasSum_inv_sq_succ_mul (c : ℝ) :
    HasSum (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) * c) ^ 2)⁻¹) (Real.pi ^ 2 / (6 * c ^ 2)) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero, sub_zero] at h
  have h' := h.mul_right ((c ^ 2)⁻¹)
  convert h' using 1
  · funext n
    rw [mul_pow, mul_inv_rev, mul_comm, one_div]
  · ring

theorem hasSum_mul_exp_neg_mul_succ {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ t * Real.exp (-(((n + 1 : ℕ) : ℝ) * c * t)))
      (t / (Real.exp (c * t) - 1)) := by
  let q := Real.exp (-(c * t))
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  have hGeom := (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left (t * q)
  convert hGeom using 1
  · funext n
    change t * Real.exp (-(((n + 1 : ℕ) : ℝ) * c * t)) = t * q * q ^ n
    rw [show -((((n + 1 : ℕ) : ℝ) * c) * t) = -(c * t) + (n : ℝ) * (-(c * t)) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul]
    change t * (q * q ^ n) = t * q * q ^ n
    ring
  · have he := Real.one_lt_exp_iff.mpr (mul_pos hc ht)
    have hD : Real.exp (c * t) - 1 ≠ 0 := (sub_pos.mpr he).ne'
    have hq : 1 - q ≠ 0 := (sub_pos.mpr hq₁).ne'
    have he0 := (Real.exp_pos (c * t)).ne'
    change t / (Real.exp (c * t) - 1) = t * q * (1 - q)⁻¹
    have heq : q * (Real.exp (c * t) - 1) = 1 - q := by
      dsimp [q]
      rw [Real.exp_neg, mul_sub, inv_mul_cancel₀ he0, mul_one]
    apply (eq_div_iff hq).mpr
    change (t / (Real.exp (c * t) - 1)) * (1 - q) = t * q
    calc
      _ = ((t / (Real.exp (c * t) - 1)) * (Real.exp (c * t) - 1)) * q := by rw [← heq]; ring
      _ = t * q := by rw [div_mul_cancel₀ _ hD]

set_option maxHeartbeats 1350000 in
theorem integral_Ioi_mul_div_exp_sub_one {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t / (Real.exp (c * t) - 1)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, t / (Real.exp (c * t) - 1)) = Real.pi ^ 2 / (6 * c ^ 2) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (t : ℝ) := t / (Real.exp (c * t) - 1)
  let f (n : ℕ) (t : ℝ) := t * Real.exp (-(((n + 1 : ℕ) : ℝ) * c * t))
  have hF : Measurable F := measurable_id.div ((measurable_id.const_mul c).exp.sub_const _)
  have hf (n : ℕ) : Measurable (f n) := measurable_id.mul ((measurable_id.const_mul _).neg.exp)
  have hPos : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hNonneg : 0 ≤ᵐ[ν] F := hPos.mono fun t ht ↦ div_nonneg ht.le
    ((sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc ht))).le)
  have hGeom : (fun t ↦ ENNReal.ofReal (F t)) =ᵐ[ν] fun t ↦ ∑' n, ENNReal.ofReal (f n t) := by
    filter_upwards [hPos] with t ht
    have h := hasSum_mul_exp_neg_mul_succ hc ht
    change ENNReal.ofReal (F t) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg ht.le (Real.exp_nonneg _)) h.summable, h.tsum_eq]
  have hInt (n : ℕ) : (∫⁻ t, ENNReal.ofReal (f n t) ∂ν) =
      ENNReal.ofReal (((((n + 1 : ℕ) : ℝ) * c) ^ 2)⁻¹) := by
    have ha : 0 < (((n + 1 : ℕ) : ℝ) * c) := by positivity
    have h := integrableOn_Ioi_mul_exp_neg_mul ha
    rw [← ofReal_integral_eq_lintegral_ofReal h (hPos.mono fun t ht ↦ mul_nonneg ht.le (Real.exp_nonneg _))]
    exact congrArg ENNReal.ofReal (integral_Ioi_mul_exp_neg_mul ha)
  have hSum := hasSum_inv_sq_succ_mul c
  have hLin : (∫⁻ t, ENNReal.ofReal (F t) ∂ν) = ENNReal.ofReal (Real.pi ^ 2 / (6 * c ^ 2)) := by
    have hM n : AEMeasurable (fun t ↦ ENNReal.ofReal (f n t)) ν :=
      (ENNReal.measurable_ofReal.comp (hf n)).aemeasurable
    rw [lintegral_congr_ae hGeom, lintegral_tsum hM]
    simp_rw [hInt]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hSum.summable, hSum.tsum_eq]
  have hI : Integrable F ν := ⟨hF.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal hNonneg, hLin]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨hI, ?_⟩
  change (∫ t, F t ∂ν) = _
  rw [integral_eq_lintegral_of_nonneg_ae hNonneg hF.aestronglyMeasurable, hLin, ENNReal.toReal_ofReal (by positivity)]

theorem logisticTailIntegral :
    IntegrableOn (fun t : ℝ ↦ t / (1 + Real.exp t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, t / (1 + Real.exp t)) = Real.pi ^ 2 / 12 := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hE : (fun t : ℝ ↦ t / (1 + Real.exp t)) =ᵐ[ν]
      fun t ↦ t / (Real.exp (1 * t) - 1) - 2 * (t / (Real.exp (2 * t) - 1)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    change 0 < t at ht
    have h := Real.one_lt_exp_iff.mpr ht
    have hD : Real.exp t - 1 ≠ 0 := (sub_pos.mpr h).ne'
    have hS : 1 + Real.exp t ≠ 0 := (by positivity : 0 < 1 + Real.exp t).ne'
    have hD₂ : Real.exp t ^ 2 - 1 ≠ 0 := by nlinarith
    rw [one_mul, show (2 : ℝ) * t = t + t by ring, Real.exp_add, ← pow_two (Real.exp t)]
    field_simp
    ring
  obtain ⟨hI, h₁⟩ := integral_Ioi_mul_div_exp_sub_one (c := 1) one_pos
  obtain ⟨hJ, h₂⟩ := integral_Ioi_mul_div_exp_sub_one (c := 2) (by norm_num)
  refine ⟨(hI.sub (hJ.const_mul 2)).congr hE.symm, ?_⟩
  rw [integral_congr_ae hE, integral_sub hI (hJ.const_mul 2), integral_const_mul, h₁, h₂]
  ring

end NHBandPoisson
