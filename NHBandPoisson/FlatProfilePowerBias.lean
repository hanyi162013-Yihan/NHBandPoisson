module

public import NHBandPoisson.FactorialCenteredSitePowerMomentLimit

/-! Normalization of the block masses cancels the linear term in the
profile power bias. The remaining error is quadratic in the flatness. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_relativeBlockPowerAverage_quadratic_bound (k : ℕ) :
    ∃ C > 0, ∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℝ}, (∑ b, m b) = 1 →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → (∀ b, |(L : ℝ) * m b - 1| ≤ ε) →
        |relativeBlockPowerAverage k m - 1| ≤ C * ε ^ 2 := by
  let f (x : ℝ) := |powerNormalizationRemainder k x|
  have hf : Continuous f := (continuous_powerNormalizationRemainder k).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 2)).bddAbove_image hf.continuousOn
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  intro L hL m hm ε hε hε₁ hFlat
  let a (b : Fin L) := (L : ℝ) * m b
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have ha : (∑ b, a b) = (L : ℝ) := by
    unfold a
    rw [← Finset.mul_sum, hm, mul_one]
  have hSub : (∑ b, (a b - 1)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ha, mul_one, sub_self]
  have hAvg : relativeBlockPowerAverage k m - 1 =
      (∑ b, (a b - 1) ^ 2 * powerNormalizationRemainder k (a b)) / (L : ℝ) := by
    simp_rw [← powerNormalizationRemainder_identity]
    simp only [relativeBlockPowerAverage, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hSub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, sub_zero]
    change (∑ b, a b ^ k) / (L : ℝ) - 1 = _
    rw [sub_div, div_self hl.ne']
  rw [hAvg, abs_div, abs_of_pos hl, div_le_iff₀ hl]
  have hTerm b : |(a b - 1) ^ 2 * powerNormalizationRemainder k (a b)| ≤ D * ε ^ 2 := by
    have hb : a b ∈ Icc (0 : ℝ) 2 := by
      have h := abs_le.mp (hFlat b)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hR : |powerNormalizationRemainder k (a b)| ≤ D :=
      (hC (mem_image_of_mem f hb)).trans (le_max_left _ _)
    have hSq : (a b - 1) ^ 2 ≤ ε ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hFlat b) 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm D]
    exact mul_le_mul hSq hR (abs_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ∑ b, |(a b - 1) ^ 2 * powerNormalizationRemainder k (a b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin L, D * ε ^ 2 := Finset.sum_le_sum fun b _ ↦ hTerm b
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

end NHBandPoisson
