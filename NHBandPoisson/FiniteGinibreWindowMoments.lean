module

public import NHBandPoisson.FiniteGinibreWindowConvergence
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Nat.Choose.Sum

/-! Uniform exponential count moments for finite Ginibre window laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_four_pow_finiteGinibreWindowStateLaw_le (N : ℕ) {B : Set ℂ}
    (hB : MeasurableSet B) (hFinite : (volume : Measure ℂ) B ≠ ⊤) :
    (∫⁻ p, (4 : ℝ≥0∞)^p.1 ∂finiteGinibreWindowStateLaw N B) ≤
      ENNReal.ofReal (Real.exp (3*((volume : Measure ℂ).real B / Real.pi))) := by
  let σ := (volume : Measure ℂ).restrict B
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hFinite
  let μ := finiteGinibreWindowStateLaw N B
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_finiteGinibreWindowStateLaw N hB
  let areaIntensity := σ.real univ / Real.pi
  have hArea : 0 ≤ areaIntensity := by dsimp [areaIntensity]; positivity
  let F (j : ℕ) (p : WindowConfigurationState) : ℝ≥0∞ := 3^j * p.1.choose j
  have hF (j : ℕ) : Measurable (F j) := measurable_const.mul
    ((measurable_of_countable (fun n : ℕ ↦ (n.choose j : ℝ≥0∞))).comp measurable_fst)
  have hp (p : WindowConfigurationState) : (4 : ℝ≥0∞)^p.1 = ∑' j, F j p := by
    have h := add_pow (3 : ℝ≥0∞) 1 p.1
    rw [show (3 + 1 : ℝ≥0∞) = 4 by norm_num] at h
    rw [tsum_eq_sum (s := Finset.range (p.1+1))]
    · simpa only [F,one_pow,mul_one] using h
    · intro j hj
      have hj' : p.1 < j := by simpa [Finset.mem_range] using hj
      simp [F,Nat.choose_eq_zero_of_lt hj']
  have hSite (j : ℕ) : (∫⁻ p, F j p ∂μ) ≤ ENNReal.ofReal ((3*areaIntensity)^j / j.factorial) := by
    have h := (finiteGinibreWindowStateLaw_hasWindowFactorialDensityAt N j hB).integral_choose
    have he : (∫⁻ p, (p.1.choose j : ℝ≥0∞) ∂μ) ≤
        ENNReal.ofReal (areaIntensity^j / j.factorial) := by
      simp_rw [← ENNReal.ofReal_natCast]
      rw [← ofReal_integral_eq_lintegral_ofReal h.1
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),h.2]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (integral_finiteGinibreDensity_le σ N j) (by positivity))
    unfold F
    have hm : Measurable (fun p : WindowConfigurationState ↦ (p.1.choose j : ℝ≥0∞)) :=
      (measurable_of_countable (fun n : ℕ ↦ (n.choose j : ℝ≥0∞))).comp measurable_fst
    rw [lintegral_const_mul _ hm]
    calc
      _ ≤ (3 : ℝ≥0∞)^j * ENNReal.ofReal (areaIntensity^j / j.factorial) := by gcongr
      _ = _ := by
        rw [mul_pow,mul_div_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
        norm_num
  simp_rw [hp]
  change (∫⁻ p, ∑' j, F j p ∂μ) ≤ _
  rw [lintegral_tsum (fun j ↦ (hF j).aemeasurable)]
  apply (ENNReal.tsum_le_tsum hSite).trans_eq
  have hexp := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (3*areaIntensity)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (NormedSpace.expSeries_div_summable (3*areaIntensity)),← hexp,
    ← Real.exp_eq_exp_ℝ]
  dsimp only [areaIntensity,σ]
  rw [measureReal_def,Measure.restrict_apply_univ,measureReal_def]

end NHBandPoisson
