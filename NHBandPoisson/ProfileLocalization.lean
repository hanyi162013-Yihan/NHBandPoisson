module

public import NHBandPoisson.ProfileTailExpectation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! From expected pair tails to a high-mass cyclic interval. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- Profiles with a ball of radius `4r` containing at least the stated mass. -/
def profileLocalized (n r : ℕ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ c : Fin (n + 1), 1 - ε ≤ normalizedProfileShare x (cyclicBlockBall c (4 * r))}

theorem measurableSet_profileLocalized (n r : ℕ) (ε : ℝ) : MeasurableSet (profileLocalized n r ε) := by
  have h : profileLocalized n r ε = ⋃ c : Fin (n + 1),
      {x | 1 - ε ≤ normalizedProfileShare x (cyclicBlockBall c (4 * r))} := by
    ext x
    simp [profileLocalized]
  rw [h]
  exact MeasurableSet.iUnion fun c ↦ measurableSet_le measurable_const
    (continuous_normalizedProfileShare (cyclicBlockBall c (4 * r))).measurable

private theorem profileTailMass_ge_of_not_localized {n r : ℕ} {ε : ℝ}
    {x : Fin n → ℝ} (hbad : x ∉ profileLocalized n r ε) : ε ≤ profileTailMass x r := by
  let T (i : Fin (n + 1)) := (cyclicBlockBall i (4 * r))ᶜ
  let Q (i : Fin (n + 1)) := normalizedProfileBlockMass x i
  have hout (i : Fin (n + 1)) : ε ≤ ∑ j ∈ T i, Q j := by
    have hs : normalizedProfileShare x (cyclicBlockBall i (4 * r)) < 1 - ε :=
      lt_of_not_ge (fun h ↦ hbad ⟨i, h⟩)
    rw [normalizedProfileShare_eq_sum] at hs
    have hsum : (∑ j ∈ cyclicBlockBall i (4 * r), Q j) + (∑ j ∈ T i, Q j) = 1 := by
      rw [Finset.sum_add_sum_compl, sum_normalizedProfileBlockMass]
    linarith only [hs, hsum]
  calc
    ε = ∑ i, Q i * ε := by rw [← Finset.sum_mul, sum_normalizedProfileBlockMass, one_mul]
    _ ≤ ∑ i, ∑ j ∈ T i, Q i * Q j := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hout i) (normalizedProfileBlockMass_nonneg x i)
    _ ≤ ∑ p ∈ profileTailPairs n r, profilePairWeight x p := by
      let E := Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2 ∈ T p.1)
      have hsub : E ⊆ profileTailPairs n r := by
        intro p hp
        have ht := Finset.mem_compl.mp ((Finset.mem_filter.mp hp).2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [mem_cyclicBlockBall] at ht
          omega⟩
      have he : (∑ i, ∑ j ∈ T i, Q i * Q j) = ∑ p ∈ E, profilePairWeight x p := by
        simp only [E, Finset.sum_filter, Fintype.sum_prod_type, profilePairWeight, Q]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simp
      rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ profilePairWeight_nonneg x p

/-- Scale chosen so the square root tail bound is at most `ε²`. -/
noncomputable def profileLocalizationRadius (W : ℕ) (ε : ℝ) : ℕ :=
  ⌈(10000 : ℝ) ^ 2 * (W + 1) / ε ^ 4⌉₊

private theorem profileLocalizationRadius_pos (W : ℕ) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ profileLocalizationRadius W ε :=
  Nat.one_le_ceil_iff.mpr (by positivity)

private theorem localization_scale_le (W : ℕ) {ε : ℝ} (hε : 0 < ε) :
    10000 * Real.sqrt ((W : ℝ) / (profileLocalizationRadius W ε : ℝ)) ≤ ε ^ 2 := by
  let r := profileLocalizationRadius W ε
  have hr : 0 < (r : ℝ) := by exact_mod_cast profileLocalizationRadius_pos W hε
  have hceil : (10000 : ℝ) ^ 2 * (W + 1) / ε ^ 4 ≤ (r : ℝ) := Nat.le_ceil _
  have hscale := (div_le_iff₀ (show 0 < ε ^ 4 by positivity)).mp hceil
  apply (sq_le_sq₀ (by positivity) (sq_nonneg ε)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
  apply (div_le_iff₀ hr).mpr
  linarith only [hscale, show (ε ^ 2) ^ 2 * (r : ℝ) = (r : ℝ) * ε ^ 4 by ring]

/-- The number of consecutive blocks needed at the localization scale. -/
theorem localizationBlockLength_le (W : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    8 * (profileLocalizationRadius W ε : ℝ) + 1 ≤
      800000009 * ((W : ℝ) + 1) / ε ^ 4 := by
  have hε4 : 0 < ε ^ 4 := by positivity
  have hlarge : 1 ≤ ((W : ℝ) + 1) / ε ^ 4 := by
    apply (le_div_iff₀ hε4).mpr
    have h : ε ^ 4 ≤ (1 : ℝ) := by
      simpa using pow_le_pow_left₀ hε.le (show ε ≤ 1 by linarith) 4
    linarith only [h, Nat.cast_nonneg (α := ℝ) W]
  have hceil :
      (profileLocalizationRadius W ε : ℝ) < (10000 : ℝ) ^ 2 * (W + 1) / ε ^ 4 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [mul_div_assoc] at hceil ⊢
  norm_num at hceil ⊢
  linarith only [hlarge, hceil]

/-- At every prescribed bulk point the conditional log profile has a high-mass
cyclic interval with probability at least `1-ε`. -/
theorem pinnedLogProfileLaw_localized (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) (hz : ‖z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (1 - ε) ≤
      pinnedLogProfileLaw m n z (profileLocalized n (profileLocalizationRadius (m + 1) ε) ε) := by
  let r := profileLocalizationRadius (m + 1) ε
  let ν := pinnedLogProfileLaw m n z
  let : IsProbabilityMeasure ν := isProbabilityMeasure_pinnedLogProfileLaw m n hn z
  have hr : 1 ≤ r := profileLocalizationRadius_pos (m + 1) hε
  let G := profileLocalized n r ε
  let f (x : Fin n → ℝ) := ENNReal.ofReal (profileTailMass x r)
  have hG : MeasurableSet G := measurableSet_profileLocalized n r ε
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (continuous_profileTailMass n r).measurable
  have hsub : Gᶜ ⊆ {x | ENNReal.ofReal ε ≤ f x} :=
    fun _ hx ↦ ENNReal.ofReal_le_ofReal (profileTailMass_ge_of_not_localized hx)
  have hbad : ν Gᶜ ≤ ENNReal.ofReal ε := calc
    _ ≤ ν {x | ENNReal.ofReal ε ≤ f x} := measure_mono hsub
    _ ≤ (∫⁻ x, f x ∂ν) / ENNReal.ofReal ε :=
      meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (ε ^ 2) / ENNReal.ofReal ε :=
      ENNReal.div_le_div_right ((lintegral_pinnedLogProfile_tail_le m n hn z hz r hr).trans
        (ENNReal.ofReal_le_ofReal (localization_scale_le (m + 1) hε))) _
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_div_of_pos hε, pow_two, mul_div_cancel_right₀ _ hε.ne']
  change ENNReal.ofReal (1 - ε) ≤ ν G
  rw [ENNReal.ofReal_sub 1 hε.le, ENNReal.ofReal_one]
  calc
    _ ≤ 1 - ν Gᶜ := tsub_le_tsub_left hbad 1
    _ = ν G := by rw [← prob_compl_eq_one_sub hG.compl, compl_compl]

end NHBandPoisson
