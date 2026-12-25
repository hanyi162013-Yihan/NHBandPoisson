module

public import NHBandPoisson.CrossoverPositiveDefectPenalty
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! One-dimensional absolute integrals for the defect coordinates in Section 16. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem lintegral_crossoverGaussian (a : ℝ) (ha : 0 < a) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-a * x ^ 2))) =
      ENNReal.ofReal (Real.sqrt (Real.pi / a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul_sq ha) (Eventually.of_forall fun x ↦ (Real.exp_pos _).le),
    integral_gaussian]

private theorem lintegral_crossoverLaplace (a : ℝ) (ha : 0 < a) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-a * |x|))) = ENNReal.ofReal (2 / a) := by
  have hpos : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * |x|))) =
      ENNReal.ofReal a⁻¹ := by
    calc
      _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * x)) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp only [abs_of_pos (mem_Ioi.mp hx)]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (neg_neg_of_pos ha)]
        simp
  have hneg : (∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-a * |x|))) =
      ENNReal.ofReal a⁻¹ := by
    calc
      _ = ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (a * x)) := by
        apply setLIntegral_congr_fun measurableSet_Iic
        intro x hx
        simp only [abs_of_nonpos (mem_Iic.mp hx), neg_mul_neg]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha 0)
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Iic ha]
        simp
  rw [← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi, hpos, hneg,
    ← ENNReal.ofReal_add (inv_nonneg.mpr ha.le) (inv_nonneg.mpr ha.le)]
  congr 1
  ring

private theorem crossoverDefectWeight_le {a B x : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hBa : B ≤ a) :
    Real.exp (-2 * a * crossoverDefectPenalty x + B * |x|) ≤
      Real.exp B * (Real.exp (-a * x ^ 2) + Real.exp (-a * |x|)) := by
  have hs : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [mul_add]
  by_cases hx : |x| ≤ 1
  · have hsq : x ^ 2 ≤ |x| := by
      rw [hs, pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) hx
    rw [crossoverDefectPenalty, min_eq_left hsq]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hx hB, mul_nonneg ha (sq_nonneg x)]
  · have hsq : |x| ≤ x ^ 2 := by
      rw [hs, pow_two]
      exact le_mul_of_one_le_right (abs_nonneg _) (le_of_not_ge hx)
    rw [crossoverDefectPenalty, min_eq_right hsq]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hBa (abs_nonneg x), hB]

/-- An arbitrary real-linear weight of fixed strength leaves the scalar defect
integral at Gaussian scale. -/
theorem lintegral_crossoverDefectWeight_le {a B : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hBa : B ≤ a) :
    (∫⁻ x : ℝ, ENNReal.ofReal
      (Real.exp (-2 * a * crossoverDefectPenalty x + B * |x|))) ≤
      ENNReal.ofReal (Real.exp B * (Real.sqrt (Real.pi / a) + 2 / a)) := by
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-a * x ^ 2))) := by
    fun_prop
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
    (crossoverDefectWeight_le ha.le hB hBa (x := x))).trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos B).le,
    ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm,
    lintegral_crossoverGaussian a ha, lintegral_crossoverLaplace a ha]
  rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (div_nonneg (by norm_num) ha.le)]

/-- On a defective coordinate, a third of the penalty supplies a uniform
exponential loss while the remaining integral retains its Gaussian scale. -/
theorem setLIntegral_crossoverDefectWeight_le {a B δ : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hBa : B ≤ a) (hδ : 0 ≤ δ) :
    (∫⁻ x : ℝ in {x | δ ≤ |x|}, ENNReal.ofReal
      (Real.exp (-3 * a * crossoverDefectPenalty x + B * |x|))) ≤
      ENNReal.ofReal (Real.exp (-a * min (δ ^ 2) δ)) *
        ENNReal.ofReal (Real.exp B * (Real.sqrt (Real.pi / a) + 2 / a)) := by
  have hs : MeasurableSet {x : ℝ | δ ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hp {x : ℝ} (hx : δ ≤ |x|) : min (δ ^ 2) δ ≤ crossoverDefectPenalty x := by
    unfold crossoverDefectPenalty
    rw [← sq_abs x]
    exact min_le_min (pow_le_pow_left₀ hδ hx _) hx
  have hb (x : ℝ) (hx : x ∈ {x : ℝ | δ ≤ |x|}) :
      ENNReal.ofReal (Real.exp (-3 * a * crossoverDefectPenalty x + B * |x|)) ≤
        ENNReal.ofReal (Real.exp (-a * min (δ ^ 2) δ)) *
          ENNReal.ofReal (Real.exp (-2 * a * crossoverDefectPenalty x + B * |x|)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (hp (show δ ≤ |x| from hx)) ha.le]
  refine (setLIntegral_mono' hs hb).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
  exact lintegral_crossoverDefectWeight_le ha hB hBa

end NHBandPoisson
