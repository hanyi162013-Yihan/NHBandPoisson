module

public import NHBandPoisson.PoissonArrivalGammaLaw

/-! Rounding a unit exponential down to a mesh gives the geometric
waiting-count formula. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

theorem real_expMeasure_one_Ici {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ici t) = Real.exp (-t) := by
  simpa only [expMeasure, Nat.cast_zero, zero_add, ite_eq_left ht, unitPoissonArrivalTail_one] using
    real_gammaMeasure_unitRate_nat_add_one_Ici 0 t

theorem ae_expMeasure_one_nonnegative : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h : expMeasure 1 (Ici 0) = 1 := by
    rw [← ofReal_measureReal (μ := expMeasure 1) (s := Ici (0 : ℝ)),
      real_expMeasure_one_Ici le_rfl]
    simp
  have hNull : expMeasure 1 (Ici 0)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub measurableSet_Ici, h, tsub_self]
  exact (measure_eq_zero_iff_ae_notMem.mp hNull).mono fun _ hx ↦ not_not.mp hx

def roundedExponentialCount (h x : ℝ) : ℕ := ⌊x / h⌋₊

theorem measurable_roundedExponentialCount (h : ℝ) : Measurable (roundedExponentialCount h) :=
  (measurable_id.div_const h).nat_floor

theorem roundedExponentialCount_eq_iff {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (n : ℕ) :
    roundedExponentialCount h x = n ↔ x ∈ Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h) := by
  rw [roundedExponentialCount, Nat.floor_eq_iff (div_nonneg hx hh.le), mem_Ico,
    le_div_iff₀ hh, div_lt_iff₀ hh]

theorem expMeasure_one_map_roundedExponentialCount_singleton {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ((expMeasure 1).map (roundedExponentialCount h)) {n} =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * h) * (1 - Real.exp (-h))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let a := (n : ℝ) * h
  let b := ((n : ℝ) + 1) * h
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hb : 0 ≤ b := mul_nonneg (by positivity) hh.le
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le
  have hM : expMeasure 1 ((roundedExponentialCount h) ⁻¹' {n}) = expMeasure 1 (Ico a b) :=
    measure_congr (ae_expMeasure_one_nonnegative.mono fun x hx ↦ propext (roundedExponentialCount_eq_iff hh hx n))
  rw [Measure.map_apply (measurable_roundedExponentialCount h) (measurableSet_singleton n), hM,
    ← ofReal_measureReal (μ := expMeasure 1) (s := Ico a b)]
  have he : Ico a b = Ici a \ Ici b := by ext x; simp [not_le]
  rw [he, measureReal_sdiff (Ici_subset_Ici.mpr hab) measurableSet_Ici,
    real_expMeasure_one_Ici ha, real_expMeasure_one_Ici hb]
  have hB : -b = -a + -h := by dsimp [a, b]; ring
  rw [hB, Real.exp_add]
  congr 1
  dsimp [a]
  ring_nf

end NHBandPoisson
