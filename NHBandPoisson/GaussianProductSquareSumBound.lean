module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-! The sum of the squares of independent centered Gaussian coordinates
concentrates around its mean when the individual variances are small. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace NHBandPoisson

def gaussianStandardFourthMoment : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

theorem gaussianStandardFourthMoment_nonneg : 0 ≤ gaussianStandardFourthMoment :=
  integral_nonneg fun _ ↦ by positivity

theorem memLp_sq_gaussianReal_zero (v : ℝ≥0) : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 v) := by
  have hm : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  have hP : MemLp id (4 : ℝ≥0∞) (gaussianReal 0 v) := memLp_id_gaussianReal 4
  have hI := hP.integrable_norm_pow' (p := 4)
  have hEq : (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ ‖id x‖ ^ 4 := by
    funext x
    rw [id_eq, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
    ring
  rw [hEq]
  exact hI

theorem integral_sq_gaussianReal_zero (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 v) = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (μ := gaussianReal 0 v) (X := id) measurable_id.aemeasurable] at h
  simpa only [id_eq, integral_id_gaussianReal, sub_zero] using h

theorem variance_sq_gaussianReal_zero_le (v : ℝ≥0) :
    variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) ≤ gaussianStandardFourthMoment * (v : ℝ) ^ 2 := by
  have hMap : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
    have hs : (Real.sqrt (v : ℝ)) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    apply congrArg (gaussianReal 0)
    exact Subtype.ext hs
  have hFourth : (∫ x, x ^ 4 ∂gaussianReal 0 v) = gaussianStandardFourthMoment * (v : ℝ) ^ 2 := by
    have hM : Measurable (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x) := by fun_prop
    have hP : Measurable (fun x : ℝ ↦ x ^ 4) := by fun_prop
    rw [← hMap, integral_map hM.aemeasurable hP.aestronglyMeasurable]
    simp only [mul_pow, integral_const_mul]
    unfold gaussianStandardFourthMoment
    rw [show Real.sqrt (v : ℝ) ^ 4 = (v : ℝ) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt v.coe_nonneg]]
    ring
  rw [variance_eq_sub (memLp_sq_gaussianReal_zero v)]
  change (∫ x, (x ^ 2) ^ 2 ∂gaussianReal 0 v) - _ ≤ _
  simp only [← pow_mul]
  exact (sub_le_self _ (sq_nonneg _)).trans_eq hFourth

theorem measure_squareSum_gaussianPi_deviation_le (N : ℕ) (v : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    let μ := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 v)
    μ {x | ε ≤ |(∑ i, x i ^ 2) - (N : ℝ) * v|} ≤
      ENNReal.ofReal ((N : ℝ) * gaussianStandardFourthMoment * (v : ℝ) ^ 2 / ε ^ 2) := by
  let μ := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 v)
  let X (x : Fin N → ℝ) := ∑ i, x i ^ 2
  have hEvalAnt (i : Fin N) : MeasurePreserving (fun x : Fin N → ℝ ↦ x i) μ (gaussianReal 0 v) :=
    measurePreserving_eval _ i
  have hLp (i : Fin N) : MemLp (fun x : Fin N → ℝ ↦ x i ^ 2) 2 μ :=
    (memLp_sq_gaussianReal_zero v).comp_measurePreserving (hEvalAnt i)
  have hX : MemLp X 2 μ := by
    simpa only [X, Finset.sum_apply] using
      memLp_finsetSum (s := Finset.univ) fun i _ ↦ hLp i
  have hMean : (∫ x, X x ∂μ) = (N : ℝ) * v := by
    unfold X
    rw [integral_finsetSum _ (fun i _ ↦ (hLp i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
    have hOne (i : Fin N) : (∫ x, x i ^ 2 ∂μ) = (v : ℝ) := by
      have hM : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
      have h := integral_map (μ := μ) (hEvalAnt i).measurable.aemeasurable hM.aestronglyMeasurable
      rw [(hEvalAnt i).map_eq] at h
      exact h.symm.trans (integral_sq_gaussianReal_zero v)
    simp_rw [hOne]
    simp [nsmul_eq_mul]
  have hV : variance X μ ≤ (N : ℝ) * gaussianStandardFourthMoment * (v : ℝ) ^ 2 := by
    have hEq : variance X μ = ∑ i : Fin N, variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
      have he : X = ∑ i : Fin N, fun x : Fin N → ℝ ↦ x i ^ 2 := by
        funext x
        simp only [X, Finset.sum_apply]
      rw [he]
      exact variance_sum_pi (μ := fun _ : Fin N ↦ gaussianReal 0 v)
        (X := fun _ x ↦ x ^ 2) (fun _ ↦ memLp_sq_gaussianReal_zero v)
    rw [hEq]
    refine (Finset.sum_le_sum fun _ _ ↦ variance_sq_gaussianReal_zero_le v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h := meas_ge_le_variance_div_sq hX hε
  rw [hMean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hV (sq_nonneg _)))

end NHBandPoisson
