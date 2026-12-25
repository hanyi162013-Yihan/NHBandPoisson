module

public import NHBandPoisson.ExpandedPathLocalizationTail
public import NHBandPoisson.ThresholdProfileLocalization
public import NHBandPoisson.OpenProfileLocalization

/-! Threshold localization for open path log profiles, including endpoints. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem profileThresholdMass_eq_one_of_not_localized {n r : ℕ} {ε : ℝ}
    {x : Fin n → ℝ} (hbad : x ∉ openProfileLocalized n r ε) : profileThresholdMass x (openProfileDistant r) ε = 1 := by
  let T (i : Fin (n + 1)) := (openBlockBall i (4 * r))ᶜ
  let Q (i : Fin (n + 1)) := normalizedProfileBlockMass x i
  have hout (i : Fin (n + 1)) : ε ≤ ∑ j ∈ T i, Q j := by
    have hs : normalizedProfileShare x (openBlockBall i (4 * r)) < 1 - ε :=
      lt_of_not_ge (fun h ↦ hbad ⟨i, h⟩)
    rw [normalizedProfileShare_eq_sum] at hs
    have hsum : (∑ j ∈ openBlockBall i (4 * r), Q j) + (∑ j ∈ T i, Q j) = 1 := by
      rw [Finset.sum_add_sum_compl, sum_normalizedProfileBlockMass]
    linarith only [hs, hsum]
  rw [← sum_normalizedProfileBlockMass x]
  apply Finset.sum_congr rfl
  intro i _
  have hsub : T i ⊆ openProfileDistant r i := by
    intro j hj
    have h := Finset.mem_compl.mp hj
    rw [mem_openBlockBall] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hi : ε ≤ normalizedProfileShare x (openProfileDistant r i) := by
    rw [normalizedProfileShare_eq_sum]
    exact (hout i).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
      normalizedProfileBlockMass_nonneg x j)
  simp [thresholdShare, hi]

private theorem threshold_log_lower {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    1 ≤ Real.log (2 / ε) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  have h4 : (2 : ℝ) * 2 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hl := Real.log_le_log (by norm_num) h4
  rw [Real.log_mul (by norm_num) (by norm_num)] at hl
  linarith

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

/-- The strengthened localization estimate under the normalized profile law. -/
theorem openPinnedLogProfileLaw_threshold_localized (m n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    ENNReal.ofReal (1 - ε) ≤
      openPinnedLogProfileLaw m n z (openProfileLocalized n (thresholdLocalizationRadius (m + 1) ε) ε) := by
  let r := thresholdLocalizationRadius (m + 1) ε
  let ν := openPinnedLogProfileLaw m n z
  let : IsProbabilityMeasure ν := isProbabilityMeasure_openPinnedLogProfileLaw m n z
  have hr : 1 ≤ r := thresholdLocalizationRadius_pos (m + 1) hε hε₁
  let G := openProfileLocalized n r ε
  have hG : MeasurableSet G := measurableSet_openProfileLocalized n r ε
  have hbad : ν Gᶜ ≤ ENNReal.ofReal ε := calc
    _ = ∫⁻ x, Gᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂ν := by
      rw [lintegral_indicator_const hG.compl, one_mul]
    _ ≤ ∫⁻ x, ENNReal.ofReal (profileThresholdMass x (openProfileDistant r) ε) ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ Gᶜ
      · rw [Set.indicator_of_mem hx, profileThresholdMass_eq_one_of_not_localized hx, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
    _ ≤ _ := (lintegral_openPinnedLogProfile_threshold_le m n z hz r hr hε (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (threshold_scale_le (m + 1) hε hε₁))
  change ENNReal.ofReal (1 - ε) ≤ ν G
  rw [ENNReal.ofReal_sub 1 hε.le, ENNReal.ofReal_one]
  calc
    _ ≤ 1 - ν Gᶜ := tsub_le_tsub_left hbad 1
    _ = ν G := by rw [← prob_compl_eq_one_sub hG.compl, compl_compl]

end NHBandPoisson
