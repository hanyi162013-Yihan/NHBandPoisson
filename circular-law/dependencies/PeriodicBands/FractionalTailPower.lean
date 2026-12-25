module

public import PeriodicBands.NearZeroTailBounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # A fractional logarithmic moment controls a power of the deep-cut tail -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem nearZeroTail_real_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ (nearZeroTail μ t).toReal :=
  ENNReal.toReal_nonneg

theorem nearZeroTail_real_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Antitone (fun t => (nearZeroTail μ t).toReal) := by
  intro s t hst
  exact ENNReal.toReal_mono (measure_ne_top μ _) (nearZeroTail_antitone μ hst)

theorem nearZeroTail_real_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (nearZeroTail μ t).toReal ≤ 1 := by
  have h : nearZeroTail μ t ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have h' := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) h
  simpa only [ENNReal.toReal_one] using h'

theorem fractional_moment_tail_power_bound (μ : Measure ℝ) {α : ℝ} (hα : 0 < α)
    (hfin : HasFiniteNearZeroMoment μ α) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 2 ≤ x → x * (nearZeroTail μ (ρ * x)).toReal ^ k ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / α)
  have hExp : 1 ≤ α * (k : ℝ) := by
    have h := (div_lt_iff₀ hα).mp hk
    nlinarith
  have hk0 : 0 < k := by
    by_contra h
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
    norm_num [hk0] at hExp
  let M := (∫⁻ z, nearZeroLoss z ^ α ∂μ).toReal / ρ ^ α
  have hM : 0 ≤ M := div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hρ.le α)
  refine ⟨k, hk0, M ^ k, pow_nonneg hM k, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hpowρ : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ α
  have hTail := nearZeroTail_real_moment_bound μ hα.le hfin (mul_pos hρ hx0)
  rw [Real.mul_rpow hρ.le hx0.le] at hTail
  have hScaled : (nearZeroTail μ (ρ * x)).toReal * x ^ α ≤ M := by
    apply (le_div_iff₀ hpowρ).mpr
    nlinarith
  have hK := pow_le_pow_left₀ (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hx0.le α)) hScaled k
  rw [mul_pow] at hK
  have hxPower : x ≤ (x ^ α) ^ k := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hExp
    simpa only [Real.rpow_one, Real.rpow_mul hx0.le, Real.rpow_natCast] using h
  calc
    _ ≤ (x ^ α) ^ k * (nearZeroTail μ (ρ * x)).toReal ^ k :=
      mul_le_mul_of_nonneg_right hxPower (pow_nonneg ENNReal.toReal_nonneg k)
    _ ≤ _ := by simpa only [mul_comm] using hK

end PeriodicBands
