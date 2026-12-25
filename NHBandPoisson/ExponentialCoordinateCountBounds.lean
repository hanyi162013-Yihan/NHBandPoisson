module

public import NHBandPoisson.ExponentialExtremeCoordinateProcess
public import NHBandPoisson.SphericalMaximumGumbel

/-! The expected number of centered exponential coordinates above a
fixed level is bounded uniformly in dimension. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace NHBandPoisson

def centeredExponentialExceedances (W : ℕ) (a : ℝ) (x : Fin W → ℝ) : Finset (Fin W) :=
  Finset.univ.filter (fun j ↦ a < x j - Real.log W)

theorem centeredExponentialExceedances_cast_eq_sum (W : ℕ) (a : ℝ) (x : Fin W → ℝ) :
    ((centeredExponentialExceedances W a x).card : ℝ≥0∞) =
      ∑ j : Fin W, {x : Fin W → ℝ | a < x j - Real.log W}.indicator (1 : (Fin W → ℝ) → ℝ≥0∞) x := by
  rw [centeredExponentialExceedances, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a < x j - Real.log W <;> simp [h]

theorem measurable_centeredExponentialExceedances_cast (W : ℕ) (a : ℝ) :
    Measurable (fun x ↦ ((centeredExponentialExceedances W a x).card : ℝ≥0∞)) := by
  simp_rw [centeredExponentialExceedances_cast_eq_sum]
  exact Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.indicator
    (measurableSet_lt measurable_const ((measurable_pi_apply j).sub_const _))

theorem lintegral_centeredExponentialExceedances {W : ℕ} (hW : 0 < W) (a : ℝ)
    (hA : 0 ≤ a + Real.log W) :
    (∫⁻ x, ((centeredExponentialExceedances W a x).card : ℝ≥0∞) ∂unitExpSample W) =
      ENNReal.ofReal (Real.exp (-a)) := by
  let E (j : Fin W) := (fun x : Fin W → ℝ ↦ x j) ⁻¹' Ioi (a + Real.log W)
  have hE (j : Fin W) : {x : Fin W → ℝ | a < x j - Real.log W} = E j := by
    ext x
    exact lt_sub_iff_add_lt
  have hMeas (j : Fin W) : MeasurableSet (E j) := (measurable_pi_apply j) measurableSet_Ioi
  have hMass (j : Fin W) : unitExpSample W (E j) = ENNReal.ofReal (Real.exp (-(a + Real.log W))) := by
    have hP : MeasurePreserving (fun x : Fin W → ℝ ↦ x j) (unitExpSample W) (expMeasure 1) :=
      measurePreserving_eval (fun _ : Fin W ↦ expMeasure 1) j
    change unitExpSample W ((fun x : Fin W → ℝ ↦ x j) ⁻¹' Ioi (a + Real.log W)) = _
    rw [← Measure.map_apply hP.measurable measurableSet_Ioi, hP.map_eq,
      ← ofReal_measureReal (measure_ne_top _ _), real_unitExp_Ioi hA]
  simp_rw [centeredExponentialExceedances_cast_eq_sum, hE]
  have hI (j : Fin W) : Measurable ((E j).indicator (1 : (Fin W → ℝ) → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator (hMeas j)
  rw [lintegral_finsetSum _ (fun j _ ↦ hI j)]
  simp_rw [lintegral_indicator_one (hMeas _), hMass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg W)]
  congr 1
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [neg_add_rev, Real.exp_add, Real.exp_neg (Real.log (W : ℝ)), Real.exp_log hW']
  field_simp

theorem measureReal_centeredExponentialExceedances_ge_le {W : ℕ} (hW : 0 < W) (a : ℝ)
    (hA : 0 ≤ a + Real.log W) (M : ℕ) (hM : 0 < M) :
    (unitExpSample W).real {x | M ≤ (centeredExponentialExceedances W a x).card} ≤
      Real.exp (-a) / M := by
  have hT := meas_ge_le_lintegral_div (μ := unitExpSample W)
    (measurable_centeredExponentialExceedances_cast W a).aemeasurable
    (show (M : ℝ≥0∞) ≠ 0 by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top M)
  rw [lintegral_centeredExponentialExceedances hW a hA] at hT
  have hEq : {x | (M : ℝ≥0∞) ≤ ((centeredExponentialExceedances W a x).card : ℝ≥0∞)} =
      {x | M ≤ (centeredExponentialExceedances W a x).card} := by
    ext x
    simp
  rw [hEq] at hT
  have hTop : ENNReal.ofReal (Real.exp (-a)) / (M : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (by exact_mod_cast hM.ne')
  exact (ENNReal.toReal_mono hTop hT).trans_eq (by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_natCast])

end NHBandPoisson
