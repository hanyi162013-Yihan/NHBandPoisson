module

public import PeriodicBands.RealEntryLaw
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Order.Compact

/-! # Positive-mass bounded intervals of both signs in the original law

The contracting-word construction needs intervals away from zero, rather
than a density assumption. They are derived here from the actual centering
and unit second moment, allowing discrete and unbounded laws.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem RealEntryLaw.not_ae_zero (L : RealEntryLaw) : ¬ (∀ᵐ x ∂L.law, x = 0) := by
  intro h
  have hSq : (fun x : ℝ => x ^ 2) =ᵐ[L.law] (fun _ => 0) := by
    filter_upwards [h] with x hx
    simp only [hx, zero_pow (by norm_num : 2 ≠ 0)]
  have hInt := integral_congr_ae hSq
  rw [L.variance, integral_zero] at hInt
  norm_num at hInt

theorem RealEntryLaw.positive_halfLine_mass (L : RealEntryLaw) : 0 < L.law (Ioi (0 : ℝ)) := by
  by_contra h
  have hZero : L.law (Ioi (0 : ℝ)) = 0 := le_antisymm (le_of_not_gt h) bot_le
  have hNonpos : ∀ᵐ x ∂L.law, x ≤ 0 := by
    apply ae_iff.mpr
    simpa only [not_le, Ioi] using hZero
  have hNonneg : 0 ≤ᵐ[L.law] (fun x : ℝ => -x) := by
    filter_upwards [hNonpos] with x hx
    exact neg_nonneg.mpr hx
  have hInt : (∫ x : ℝ, -x ∂L.law) = 0 := by rw [integral_neg, L.centered, neg_zero]
  have hEq := (integral_eq_zero_iff_of_nonneg_ae hNonneg L.integrable.neg).mp hInt
  apply L.not_ae_zero
  filter_upwards [hEq] with x hx
  change -x = 0 at hx
  linarith

theorem RealEntryLaw.negative_halfLine_mass (L : RealEntryLaw) : 0 < L.law (Iio (0 : ℝ)) := by
  by_contra h
  have hZero : L.law (Iio (0 : ℝ)) = 0 := le_antisymm (le_of_not_gt h) bot_le
  have hNonneg : ∀ᵐ x ∂L.law, 0 ≤ x := by
    apply ae_iff.mpr
    simpa only [not_le, Iio] using hZero
  have hEq := (integral_eq_zero_iff_of_nonneg_ae hNonneg L.integrable).mp L.centered
  exact L.not_ae_zero hEq

theorem positive_mass_compact_interval (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hMass : 0 < μ (Ioi (0 : ℝ))) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ 0 < μ (Icc a b) := by
  obtain ⟨K, hKsub, hK, hμK⟩ := isOpen_Ioi.exists_lt_isCompact hMass
  have hKne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, measure_empty] at hμK
    exact (lt_irrefl _) hμK
  obtain ⟨a, ha, hMin⟩ := hK.exists_isMinOn hKne continuous_id.continuousOn
  obtain ⟨b, hb, hMax⟩ := hK.exists_isMaxOn hKne continuous_id.continuousOn
  have hSub : K ⊆ Icc a b := by
    intro x hx
    exact ⟨hMin hx, hMax hx⟩
  exact ⟨a, b, hKsub ha, hMin hb, hμK.trans_le (measure_mono hSub)⟩

theorem negative_mass_compact_interval (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hMass : 0 < μ (Iio (0 : ℝ))) :
    ∃ a b : ℝ, a ≤ b ∧ b < 0 ∧ 0 < μ (Icc a b) := by
  obtain ⟨K, hKsub, hK, hμK⟩ := isOpen_Iio.exists_lt_isCompact hMass
  have hKne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, measure_empty] at hμK
    exact (lt_irrefl _) hμK
  obtain ⟨a, ha, hMin⟩ := hK.exists_isMinOn hKne continuous_id.continuousOn
  obtain ⟨b, hb, hMax⟩ := hK.exists_isMaxOn hKne continuous_id.continuousOn
  have hSub : K ⊆ Icc a b := by
    intro x hx
    exact ⟨hMin hx, hMax hx⟩
  exact ⟨a, b, hMin hb, hKsub hb, hμK.trans_le (measure_mono hSub)⟩

theorem RealEntryLaw.two_sided_compact_intervals (L : RealEntryLaw) :
    ∃ apos bpos aneg bneg : ℝ, 0 < apos ∧ apos ≤ bpos ∧ aneg ≤ bneg ∧ bneg < 0 ∧
      0 < L.law (Icc apos bpos) ∧ 0 < L.law (Icc aneg bneg) := by
  obtain ⟨apos, bpos, ha, hab, hPos⟩ := positive_mass_compact_interval L.law L.positive_halfLine_mass
  obtain ⟨aneg, bneg, hcd, hb, hNeg⟩ := negative_mass_compact_interval L.law L.negative_halfLine_mass
  exact ⟨apos, bpos, aneg, bneg, ha, hab, hcd, hb, hPos, hNeg⟩

end PeriodicBands
