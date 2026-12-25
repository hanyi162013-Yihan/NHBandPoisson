module

public import NHBandPoisson.ExponentialMaximumGumbel
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The exponential sample mean has variance the reciprocal width, and
the maximum has a union-bound tail on the logarithmic scale. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

theorem memLp_unitExp_two : MemLp (fun x : ℝ ↦ x) 2 (expMeasure 1) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 (integrable_unitExp_pow 2)

theorem variance_unitExp : variance (fun x : ℝ ↦ x) (expMeasure 1) = 1 := by
  rw [variance_eq_sub memLp_unitExp_two]
  have h₁ : (∫ x : ℝ, x ∂expMeasure 1) = 1 := by simpa using integral_unitExp_pow 1
  change (∫ x : ℝ, x ^ 2 ∂expMeasure 1) - (∫ x : ℝ, x ∂expMeasure 1) ^ 2 = 1
  rw [integral_unitExp_pow 2, h₁]
  norm_num

theorem memLp_unitExpSample_powerAverage_one (W : ℕ) :
    MemLp (powerAverage (W := W) 1) 2 (unitExpSample W) := by
  have h (i : Fin W) : MemLp (fun x : Fin W → ℝ ↦ x i) 2 (unitExpSample W) :=
    memLp_unitExp_two.comp_measurePreserving (measurePreserving_eval (fun _ : Fin W ↦ expMeasure 1) i)
  have hSum := memLp_finsetSum (μ := unitExpSample W) (Finset.univ : Finset (Fin W)) (fun i _ ↦ h i)
  have hAvg := hSum.const_mul (W : ℝ)⁻¹
  change MemLp (fun x : Fin W → ℝ ↦ powerAverage 1 x) 2 (unitExpSample W)
  simpa only [powerAverage, pow_one, div_eq_inv_mul] using hAvg

theorem integral_unitExpSample_powerAverage_one {W : ℕ} (hW : 0 < W) :
    (∫ x, powerAverage 1 x ∂unitExpSample W) = 1 := by
  have hW₀ : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hP (i : Fin W) : MeasurePreserving (fun x : Fin W → ℝ ↦ x i) (unitExpSample W) (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin W ↦ expMeasure 1) i
  have hI (i : Fin W) : Integrable (fun x : Fin W → ℝ ↦ x i) (unitExpSample W) :=
    (memLp_unitExp_two.comp_measurePreserving (hP i)).integrable (by norm_num)
  have hMean (i : Fin W) : (∫ x : Fin W → ℝ, x i ∂unitExpSample W) = 1 := by
    have he := integral_map (μ := unitExpSample W) (hP i).measurable.aemeasurable
      (measurable_id (α := ℝ)).aestronglyMeasurable
    rw [(hP i).map_eq] at he
    change (∫ y : ℝ, y ∂expMeasure 1) = ∫ x : Fin W → ℝ, x i ∂unitExpSample W at he
    exact he.symm.trans (by simpa using integral_unitExp_pow 1)
  simp_rw [powerAverage, pow_one, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hI i)]
  simp only [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hW₀]

theorem variance_unitExpSample_powerAverage_one {W : ℕ} (hW : 0 < W) :
    variance (powerAverage (W := W) 1) (unitExpSample W) = (W : ℝ)⁻¹ := by
  have hW₀ : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hSum : variance (∑ i : Fin W, fun x : Fin W → ℝ ↦ x i) (unitExpSample W) = W := by
    change variance (∑ i : Fin W, fun x : Fin W → ℝ ↦ x i)
      (Measure.pi (fun _ : Fin W ↦ expMeasure 1)) = _
    rw [variance_sum_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ memLp_unitExp_two)]
    simp [variance_unitExp]
  have hEq : powerAverage (W := W) 1 =
      fun x ↦ (W : ℝ)⁻¹ * (∑ i : Fin W, fun y : Fin W → ℝ ↦ y i) x := by
    funext x
    simp [powerAverage, div_eq_inv_mul, Finset.sum_apply]
  rw [hEq, variance_const_mul, hSum]
  field_simp

theorem measureReal_unitExpSample_averageDeviation_le {W : ℕ} (hW : 0 < W) {a : ℝ} (ha : 0 < a) :
    (unitExpSample W).real {x | a ≤ |powerAverage 1 x - 1|} ≤ (W : ℝ)⁻¹ / a ^ 2 := by
  have h := meas_ge_le_variance_div_sq (memLp_unitExpSample_powerAverage_one W) ha
  rw [integral_unitExpSample_powerAverage_one hW, variance_unitExpSample_powerAverage_one hW] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem measureReal_unitExpSample_maximum_gt_le {W : ℕ} (hW : 0 < W) {t : ℝ} (ht : 0 ≤ t) :
    (unitExpSample W).real {x | t < finiteRealMaximum W x} ≤ (W : ℝ) * Real.exp (-t) := by
  let E (i : Fin W) := {x : Fin W → ℝ | t < x i}
  have hE : {x | t < finiteRealMaximum W x} = ⋃ i, E i := by
    ext x
    rw [mem_iUnion]
    change t < finiteRealMaximum W x ↔ ∃ i, t < x i
    rw [← not_le, finiteRealMaximum_le_iff hW]
    simp only [not_forall, not_le]
  have hMass (i : Fin W) : (unitExpSample W).real (E i) = Real.exp (-t) := by
    change (unitExpSample W).real ((fun x : Fin W → ℝ ↦ x i) ⁻¹' Ioi t) = _
    have hP : MeasurePreserving (fun x : Fin W → ℝ ↦ x i) (unitExpSample W) (expMeasure 1) :=
      measurePreserving_eval (fun _ : Fin W ↦ expMeasure 1) i
    rw [← map_measureReal_apply hP.measurable measurableSet_Ioi, hP.map_eq, real_unitExp_Ioi ht]
  rw [hE]
  apply (measureReal_iUnion_fintype_le (μ := unitExpSample W) E).trans_eq
  simp [hMass, nsmul_eq_mul]

theorem finiteRealMaximum_div_pos {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ) {c : ℝ} (hc : 0 < c) :
    finiteRealMaximum W (fun j ↦ x j / c) = finiteRealMaximum W x / c := by
  apply le_antisymm
  · apply (finiteRealMaximum_le_iff hW _ _).mpr
    intro j
    exact div_le_div_of_nonneg_right ((finiteRealMaximum_le_iff hW x _).mp le_rfl j) hc.le
  · apply (div_le_iff₀ hc).mpr
    apply (finiteRealMaximum_le_iff hW x _).mpr
    intro j
    exact (div_le_iff₀ hc).mp ((finiteRealMaximum_le_iff hW (fun j ↦ x j / c) _).mp le_rfl j)

theorem powerAverage_one_le_maximum {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ) :
    powerAverage 1 x ≤ finiteRealMaximum W x := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  unfold powerAverage
  apply (div_le_iff₀ hW').mpr
  calc
    _ ≤ ∑ _ : Fin W, finiteRealMaximum W x := by
      simp_rw [pow_one]
      exact Finset.sum_le_sum fun i _ ↦ (finiteRealMaximum_le_iff hW x _).mp le_rfl i
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

end NHBandPoisson
