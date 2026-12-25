module

public import NHBandPoisson.PoissonSwitchStrongLawNat

/-! The strong law holds for every real segment length tending to
infinity. The readout is the count of actual nearest ties. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_realCount_div_of_nat {A : ℝ → ℝ} (hA : Monotone A) (hPos : ∀ t, 0 ≤ A t)
    {c : ℝ} (hNat : Tendsto (fun n : ℕ ↦ A (n:ℝ)/(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ A t/t) atTop (𝓝 c) := by
  have hNext : Tendsto (fun n : ℕ ↦ A ((n:ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 c) := by
    refine (hNat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    change A (((n+1:ℕ):ℝ))/(((n+1:ℕ):ℝ)) = _
    rw [Nat.cast_add,Nat.cast_one]
  have hLower : Tendsto (fun n : ℕ ↦ A (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 c) := by
    have h := hNat.mul tendsto_nat_div_succ
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp [hn'.ne']
  have hUpper : Tendsto (fun n : ℕ ↦ A ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 c) := by
    have h := hNext.mul (tendsto_nat_div_succ.inv₀ one_ne_zero)
    rw [inv_one,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    change (A ((n:ℝ)+1)/((n:ℝ)+1))*((n:ℝ)/((n:ℝ)+1))⁻¹ = _
    field_simp [hn'.ne']
  have hFloor : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hBetween : ∀ᶠ t : ℝ in atTop,
      A (⌊t⌋₊:ℝ)/((⌊t⌋₊:ℝ)+1) ≤ A t/t ∧ A t/t ≤ A ((⌊t⌋₊:ℝ)+1)/(⌊t⌋₊:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),hFloor.eventually (eventually_gt_atTop (0:ℕ))] with t ht hn
    have hN : 0 < (⌊t⌋₊:ℝ) := by exact_mod_cast hn
    have hLo := Nat.floor_le ht.le
    have hHi := (Nat.lt_floor_add_one t).le
    exact ⟨(div_le_div_of_nonneg_right (hA hLo) (by positivity)).trans
      (div_le_div_of_nonneg_left (hPos t) ht hHi),
      (div_le_div_of_nonneg_right (hA hHi) ht.le).trans
        (div_le_div_of_nonneg_left (hPos _) hN hLo)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hLower.comp hFloor) (hUpper.comp hFloor)
    (hBetween.mono fun _ h ↦ h.1) (hBetween.mono fun _ h ↦ h.2)

namespace PlanarPoissonSample

theorem ae_tendsto_poissonLineSwitchRate :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ (poissonLineSwitchCount (Ioo 0 r) p).toReal/r) atTop (𝓝 (4/Real.pi)) := by
  filter_upwards [ae_tendsto_poissonLineSwitchRate_nat] with p hp
  exact tendsto_realCount_div_of_nat (monotone_poissonLineSwitchCount_toReal p) (fun _ ↦ ENNReal.toReal_nonneg) hp

theorem ae_tendsto_ncard_segmentNearestTieTimes_div :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ ((segmentNearestTieTimes r p).ncard:ℝ)/r) atTop (𝓝 (4/Real.pi)) := by
  filter_upwards [ae_tendsto_poissonLineSwitchRate,ae_poissonLineSwitchObservation_measure_eq_count] with p hp hM
  refine hp.congr fun r ↦ ?_
  let M := (poissonLineSwitchObservation p).measure
  let K := nearestTieTimes (radialSpectralPoint p)
  have hFin : M (Ioo 0 r) < ∞ :=
    (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ := M))
  have he : M (Ioo 0 r) = Measure.count (Ioo 0 r ∩ K) := by
    change (poissonLineSwitchObservation p).measure (Ioo 0 r) = _
    rw [hM,Measure.restrict_apply measurableSet_Ioo]
  have hf := Measure.count_apply_lt_top.mp (he ▸ hFin)
  change (M (Ioo 0 r)).toReal/r = ((K ∩ Ioo 0 r).ncard:ℝ)/r
  rw [he,Measure.count_apply hf.measurableSet,← hf.cast_ncard_eq,inter_comm]
  simp

end PlanarPoissonSample

end NHBandPoisson
