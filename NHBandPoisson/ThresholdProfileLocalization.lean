module

public import NHBandPoisson.ThresholdTailExpectation
public import NHBandPoisson.ProfileLocalization

/-! The sharper localization scale from the expanded paper. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem profileThresholdMass_eq_one_of_not_localized {n r : ℕ} {ε : ℝ}
    {x : Fin n → ℝ} (hbad : x ∉ profileLocalized n r ε) : profileThresholdMass x (profileDistant r) ε = 1 := by
  let T (i : Fin (n + 1)) := (cyclicBlockBall i (4 * r))ᶜ
  let Q (i : Fin (n + 1)) := normalizedProfileBlockMass x i
  have hout (i : Fin (n + 1)) : ε ≤ ∑ j ∈ T i, Q j := by
    have hs : normalizedProfileShare x (cyclicBlockBall i (4 * r)) < 1 - ε :=
      lt_of_not_ge (fun h ↦ hbad ⟨i, h⟩)
    rw [normalizedProfileShare_eq_sum] at hs
    have hsum : (∑ j ∈ cyclicBlockBall i (4 * r), Q j) + (∑ j ∈ T i, Q j) = 1 := by
      rw [Finset.sum_add_sum_compl, sum_normalizedProfileBlockMass]
    linarith only [hs, hsum]
  rw [← sum_normalizedProfileBlockMass x]
  apply Finset.sum_congr rfl
  intro i _
  have hsub : T i ⊆ profileDistant r i := by
    intro j hj
    have h := Finset.mem_compl.mp hj
    rw [mem_cyclicBlockBall] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hi : ε ≤ normalizedProfileShare x (profileDistant r i) := by
    rw [normalizedProfileShare_eq_sum]
    exact (hout i).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
      normalizedProfileBlockMass_nonneg x j)
  simp [thresholdShare, hi]

/-- The log factor allows the threshold method to use ε⁻² instead of ε⁻⁴. -/
noncomputable def thresholdLocalizationRadius (W : ℕ) (ε : ℝ) :=
  ⌈(80000 : ℝ) ^ 2 * ((W : ℝ) + 1) * Real.log (2 / ε) ^ 2 / ε ^ 2⌉₊

private theorem threshold_log_lower {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    1 ≤ Real.log (2 / ε) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  have h4 : (2 : ℝ) * 2 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hl := Real.log_le_log (by norm_num) h4
  rw [Real.log_mul (by norm_num) (by norm_num)] at hl
  linarith

theorem thresholdLocalizationRadius_pos (W : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    1 ≤ thresholdLocalizationRadius W ε := by
  have hl : 0 < Real.log (2 / ε) := lt_of_lt_of_le zero_lt_one (threshold_log_lower hε hε₁)
  exact Nat.ceil_pos.mpr (by positivity)

private theorem threshold_scale_le (W : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    20000 * Real.sqrt ((W : ℝ) / (thresholdLocalizationRadius W ε : ℝ)) *
        (Real.log (1 / ε) + 4 * Real.log 2) ≤ ε := by
  let r := thresholdLocalizationRadius W ε
  have hr : 0 < (r : ℝ) := by exact_mod_cast thresholdLocalizationRadius_pos W hε hε₁
  have hceil : (80000 : ℝ) ^ 2 * ((W : ℝ) + 1) * Real.log (2 / ε) ^ 2 / ε ^ 2 ≤ (r : ℝ) :=
    Nat.le_ceil _
  have hscale := (div_le_iff₀ (sq_pos_of_pos hε)).mp hceil
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  have hl' : 0 ≤ Real.log (2 / ε) := zero_le_one.trans (threshold_log_lower hε hε₁)
  have hlog : Real.log (1 / ε) + 4 * Real.log 2 ≤ 4 * Real.log (2 / ε) := by
    rw [show 2 / ε = 1 / ε * 2 by ring, Real.log_mul (by positivity) (by norm_num)]
    linarith
  calc
    _ ≤ 20000 * Real.sqrt ((W : ℝ) / (r : ℝ)) * (4 * Real.log (2 / ε)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 80000 * Real.log (2 / ε) * Real.sqrt ((W : ℝ) / (r : ℝ)) := by ring
    _ ≤ ε := by
      apply (sq_le_sq₀ (by positivity) hε.le).mp
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, mul_pow]
      apply (div_le_iff₀ hr).mpr
      linarith only [hscale, sq_nonneg (Real.log (2 / ε))]

theorem thresholdBlockLength_le (W : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    8 * (thresholdLocalizationRadius W ε : ℝ) + 1 ≤
      51200000009 * ((W : ℝ) + 1) * Real.log (2 / ε) ^ 2 / ε ^ 2 := by
  have hlarge : 1 ≤ ((W : ℝ) + 1) * Real.log (2 / ε) ^ 2 / ε ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    have hle : ε ^ 2 ≤ (1 : ℝ) := by
      simpa using pow_le_pow_left₀ hε.le (show ε ≤ 1 by linarith) 2
    have hl : 1 ≤ Real.log (2 / ε) ^ 2 := one_le_pow₀ (threshold_log_lower hε hε₁)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) W) (sq_nonneg (Real.log (2 / ε)))]
  have hc : (thresholdLocalizationRadius W ε : ℝ) <
      (80000 : ℝ) ^ 2 * ((W : ℝ) + 1) * Real.log (2 / ε) ^ 2 / ε ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [mul_assoc, mul_div_assoc] at hc ⊢
  linarith only [hlarge, hc]

/-- The strengthened localization estimate under the normalized profile law. -/
theorem pinnedLogProfileLaw_threshold_localized (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) (hz : ‖z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    ENNReal.ofReal (1 - ε) ≤
      pinnedLogProfileLaw m n z (profileLocalized n (thresholdLocalizationRadius (m + 1) ε) ε) := by
  let r := thresholdLocalizationRadius (m + 1) ε
  let ν := pinnedLogProfileLaw m n z
  let : IsProbabilityMeasure ν := isProbabilityMeasure_pinnedLogProfileLaw m n hn z
  have hr : 1 ≤ r := thresholdLocalizationRadius_pos (m + 1) hε hε₁
  let G := profileLocalized n r ε
  have hG : MeasurableSet G := measurableSet_profileLocalized n r ε
  have hbad : ν Gᶜ ≤ ENNReal.ofReal ε := calc
    _ = ∫⁻ x, Gᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂ν := by
      rw [lintegral_indicator_const hG.compl, one_mul]
    _ ≤ ∫⁻ x, ENNReal.ofReal (profileThresholdMass x (profileDistant r) ε) ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ Gᶜ
      · rw [Set.indicator_of_mem hx, profileThresholdMass_eq_one_of_not_localized hx, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
    _ ≤ _ := (lintegral_pinnedLogProfile_threshold_le m n hn z hz r hr hε (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (threshold_scale_le (m + 1) hε hε₁))
  change ENNReal.ofReal (1 - ε) ≤ ν G
  rw [ENNReal.ofReal_sub 1 hε.le, ENNReal.ofReal_one]
  calc
    _ ≤ 1 - ν Gᶜ := tsub_le_tsub_left hbad 1
    _ = ν G := by rw [← prob_compl_eq_one_sub hG.compl, compl_compl]

end NHBandPoisson

