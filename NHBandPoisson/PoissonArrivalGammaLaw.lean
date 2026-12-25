module

public import NHBandPoisson.PoissonOrderedArrivalLaw
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Each ordered radial-area arrival has the corresponding
unit-rate gamma law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Interval

namespace NHBandPoisson

def unitPoissonArrivalDensity (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * t ^ k / (k.factorial : ℝ)

theorem continuous_unitPoissonArrivalDensity (k : ℕ) : Continuous (unitPoissonArrivalDensity k) := by
  unfold unitPoissonArrivalDensity
  fun_prop

theorem unitPoissonArrivalTail_succ_add (k : ℕ) (t : ℝ) :
    unitPoissonArrivalTail (k + 1) t = unitPoissonArrivalTail k t + unitPoissonArrivalDensity k t := by
  unfold unitPoissonArrivalTail unitPoissonArrivalDensity
  rw [Finset.sum_range_succ]

theorem unitPoissonArrivalTail_succ_zero (k : ℕ) : unitPoissonArrivalTail (k + 1) 0 = 1 := by
  induction k with
  | zero => simp [unitPoissonArrivalTail_one]
  | succ k ih =>
      rw [unitPoissonArrivalTail_succ_add, ih]
      simp [unitPoissonArrivalDensity]

theorem hasDerivAt_unitPoissonArrivalDensity_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (unitPoissonArrivalDensity (k + 1))
      (unitPoissonArrivalDensity k t - unitPoissonArrivalDensity (k + 1) t) t := by
  have hE : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa only [id_eq, neg_one_mul, mul_neg, mul_one, Function.comp_def] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have h := (hE.mul ((hasDerivAt_id t).pow (k + 1))).div_const (((k + 1).factorial : ℕ) : ℝ)
  convert h using 1
  · rfl
  · simp only [unitPoissonArrivalDensity, Pi.pow_apply, id_eq, Nat.add_sub_cancel,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hn : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk, hn]
    ring

theorem hasDerivAt_unitPoissonArrivalTail_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (unitPoissonArrivalTail (k + 1)) (-unitPoissonArrivalDensity k t) t := by
  induction k with
  | zero =>
      have hE : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa only [id_eq, neg_one_mul, mul_neg, mul_one, Function.comp_def] using
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      rw [show unitPoissonArrivalTail 1 = (fun x ↦ Real.exp (-x)) from funext unitPoissonArrivalTail_one]
      simpa [unitPoissonArrivalDensity] using hE
  | succ k ih =>
      have he : unitPoissonArrivalTail (k + 1 + 1) =
          unitPoissonArrivalTail (k + 1) + unitPoissonArrivalDensity (k + 1) :=
        funext (unitPoissonArrivalTail_succ_add (k + 1))
      rw [he]
      have h := ih.add (hasDerivAt_unitPoissonArrivalDensity_succ k t)
      convert h using 1
      ring

theorem gammaPDFReal_unitRate_nat_add_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    gammaPDFReal ((k : ℝ) + 1) 1 t = unitPoissonArrivalDensity k t := by
  rw [gammaPDFReal, ite_eq_left ht, Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
    Real.rpow_natCast, one_mul, unitPoissonArrivalDensity]
  ring

theorem cdf_gammaMeasure_unitRate_nat_add_one (k : ℕ) (t : ℝ) :
    cdf (gammaMeasure ((k : ℝ) + 1) 1) t =
      if 0 ≤ t then 1 - unitPoissonArrivalTail (k + 1) t else 0 := by
  rw [cdf_gammaMeasure_eq_integral (by positivity : 0 < (k : ℝ) + 1) zero_lt_one]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    have hRestrict : (∫ x in Icc 0 t, gammaPDFReal ((k : ℝ) + 1) 1 x) =
        ∫ x in Iic t, gammaPDFReal ((k : ℝ) + 1) 1 x := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Icc_subset_Iic_self
      intro x hx
      have hn : ¬ 0 ≤ x := fun h ↦ hx.2 ⟨h, hx.1⟩
      simp [gammaPDFReal, hn]
    rw [← hRestrict]
    have hInt : (∫ x in Icc 0 t, gammaPDFReal ((k : ℝ) + 1) 1 x) =
        ∫ x in Icc 0 t, unitPoissonArrivalDensity k x :=
      setIntegral_congr_fun measurableSet_Icc fun _ hx ↦ gammaPDFReal_unitRate_nat_add_one k hx.1
    rw [hInt, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := -unitPoissonArrivalTail (k + 1)) (f' := unitPoissonArrivalDensity k)
      (fun x _ ↦ by simpa only [neg_neg] using (hasDerivAt_unitPoissonArrivalTail_succ k x).neg)
      ((continuous_unitPoissonArrivalDensity k).intervalIntegrable 0 t)
    rw [hFTC]
    simp only [Pi.neg_apply, unitPoissonArrivalTail_succ_zero]
    ring
  · rw [ite_eq_right ht]
    calc
      _ = ∫ _x in Iic t, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        have hn : ¬ 0 ≤ x := fun h ↦ ht (h.trans (mem_Iic.mp hx))
        simp [gammaPDFReal, hn]
      _ = _ := by simp

theorem real_gammaMeasure_unitRate_nat_add_one_Ici (k : ℕ) (t : ℝ) :
    (gammaMeasure ((k : ℝ) + 1) 1).real (Ici t) =
      if 0 ≤ t then unitPoissonArrivalTail (k + 1) t else 1 := by
  let γ := gammaMeasure ((k : ℝ) + 1) 1
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have hSing : γ {t} = 0 := by
    unfold γ gammaMeasure
    rw [withDensity_apply _ (measurableSet_singleton t), setLIntegral_measure_zero _ _ (measure_singleton t)]
  have hUnion : Iic t = Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
  have hEq : γ (Iic t) = γ (Iio t) := by
    rw [hUnion]
    exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hSing, add_zero]))
      (measure_mono subset_union_left)
  change γ.real (Ici t) = _
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    show γ.real (Iio t) = γ.real (Iic t) from congrArg ENNReal.toReal hEq.symm,
    ← cdf_eq_real]
  change 1 - cdf (gammaMeasure ((k : ℝ) + 1) 1) t = _
  rw [cdf_gammaMeasure_unitRate_nat_add_one]
  split_ifs <;> ring

namespace PlanarPoissonSample

theorem map_law_radialAreaArrival_gamma (k : ℕ) :
    law.map (fun x ↦ radialAreaArrival x k) = gammaMeasure ((k : ℝ) + 1) 1 := by
  have hM : Measurable (fun x ↦ radialAreaArrival x k) :=
    (measurable_pi_apply k).comp measurable_radialAreaArrival
  have : IsProbabilityMeasure (gammaMeasure ((k : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  apply Measure.ext_of_Ici
  intro t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply hM measurableSet_Ici]
  change law.real {x | t ≤ radialAreaArrival x k} = (gammaMeasure ((k : ℝ) + 1) 1).real (Ici t)
  rw [real_gammaMeasure_unitRate_nat_add_one_Ici]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, real_law_radialAreaArrival_ge ht]
  · rw [ite_eq_right ht, show {x | t ≤ radialAreaArrival x k} = univ from
      eq_univ_iff_forall.mpr fun x ↦ (le_of_not_ge ht).trans (radialArea_nonneg _), probReal_univ]

theorem map_law_firstRadialAreaArrival_exp :
    law.map (fun x ↦ radialAreaArrival x 0) = expMeasure 1 := by
  simpa [expMeasure] using map_law_radialAreaArrival_gamma 0

end PlanarPoissonSample

end NHBandPoisson
