module

public import NHBandPoisson.PoissonSwitchFourthPowerConcentration
public import NHBandPoisson.MonotoneCountSubsequenceLimit

/-! The count divided by length tends almost surely to the intensity.
The summable fourth-power estimates extend to all integer lengths. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_nat_div_succ :
    Tendsto (fun n : ℕ ↦ (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  change 1-1/((n+1:ℕ):ℝ) = (n:ℝ)/((n:ℝ)+1)
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  ring

namespace PlanarPoissonSample

theorem monotone_poissonLineSwitchCount_toReal (p : State) :
    Monotone (fun r : ℝ ↦ (poissonLineSwitchCount (Ioo 0 r) p).toReal) := by
  intro r s hrs
  let M := (poissonLineSwitchObservation p).measure
  change (M (Ioo 0 r)).toReal ≤ (M (Ioo 0 s)).toReal
  have hFin : M (Ioo 0 s) ≠ ∞ :=
    ((measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ := M))).ne
  exact ENNReal.toReal_mono hFin (measure_mono (Ioo_subset_Ioo_right hrs))

theorem ae_tendsto_poissonLineSwitchRate_fourth_powers :
    ∀ᵐ p ∂law, Tendsto (fun k : ℕ ↦
      (poissonLineSwitchCount (Ioo 0 (((k+1)^4:ℕ):ℝ)) p).toReal/(((k+1)^4:ℕ):ℝ))
      atTop (𝓝 (4/Real.pi)) := by
  let E (j : ℕ) := 1/((j:ℝ)+1)
  have hE (j : ℕ) : 0 < E j := by dsimp only [E]; positivity
  have hAll := ae_all_iff.mpr fun j ↦ ae_eventually_clippedPoissonSwitchFourthPowerMean_error (hE j)
  filter_upwards [hAll,ae_eventually_unitSwitchCount_le_on_fourth_power_ranges,
    ae_poissonLineSwitchCount_Ioo_nat_eq_sum_unit] with p hAll hS hSum
  let A (k : ℕ) := clippedPoissonSwitchSum (k+1) ((k+1)^4) p/(((k+1)^4:ℕ):ℝ)
  let B (k : ℕ) := clippedPoissonUnitSwitchMean (k+1)
  have hAB : Tendsto (fun k ↦ A k-B k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [hAll j] with k hk
    rw [Real.dist_eq,sub_zero]
    exact (show |A k-B k| < E j from hk).trans hj
  have hB : Tendsto B atTop (𝓝 (4/Real.pi)) :=
    tendsto_clippedPoissonUnitSwitchMean.comp (tendsto_add_atTop_nat 1)
  have hA : Tendsto A atTop (𝓝 (4/Real.pi)) := by
    have h := hAB.add hB
    rw [zero_add] at h
    exact h.congr fun k ↦ sub_add_cancel (A k) (B k)
  apply hA.congr'
  filter_upwards [hS] with k hK
  have he : clippedPoissonSwitchSum (k+1) ((k+1)^4) p =
      (poissonLineSwitchCount (Ioo 0 (((k+1)^4:ℕ):ℝ)) p).toReal := by
    rw [hSum ((k+1)^4),ENNReal.toReal_sum (fun _ _ ↦ ENNReal.natCast_ne_top _),clippedPoissonSwitchSum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [clippedPoissonUnitSwitchCount,min_eq_right (hK j hj),ENNReal.toReal_natCast]
  change clippedPoissonSwitchSum (k+1) ((k+1)^4) p/(((k+1)^4:ℕ):ℝ) = _
  rw [he]

theorem ae_tendsto_poissonLineSwitchRate_nat :
    ∀ᵐ p ∂law, Tendsto (fun n : ℕ ↦ (poissonLineSwitchCount (Ioo 0 (n:ℝ)) p).toReal/(n:ℝ))
      atTop (𝓝 (4/Real.pi)) := by
  filter_upwards [ae_tendsto_poissonLineSwitchRate_fourth_powers] with p hp
  let A (n : ℕ) := (poissonLineSwitchCount (Ioo 0 (n:ℝ)) p).toReal
  let s (k : ℕ) := (k+1)^4
  have hA : Monotone A :=
    (monotone_poissonLineSwitchCount_toReal p).comp (fun _ _ h ↦ by exact_mod_cast h)
  have hs : Monotone s := fun _ _ h ↦ pow_le_pow_left₀ (Nat.zero_le _) (Nat.add_le_add_right h 1) 4
  have hSp (k : ℕ) : 0 < s k := by dsimp only [s]; positivity
  have hS : Tendsto s atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun k ↦ (s k:ℝ)/(s (k+1):ℝ)) atTop (𝓝 1) := by
    have h := ((tendsto_nat_div_succ.comp (tendsto_add_atTop_nat 1))).pow 4
    rw [one_pow] at h
    refine h.congr fun k ↦ ?_
    simp only [s,Function.comp_apply,Nat.cast_pow,Nat.cast_add,Nat.cast_one,div_pow]
  exact tendsto_natCount_div_of_subsequence hA (fun _ ↦ ENNReal.toReal_nonneg) hs hSp hS hp hR

end PlanarPoissonSample

end NHBandPoisson
