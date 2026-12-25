module

public import PeriodicBands.TailScaleExtraction
public import PeriodicBands.FractionalCutSuppression

/-! # The tail-scale and independent-packet estimate behind (3.2)--(3.3)

This concerns actual independent label packets. Identifying them with the
disjoint crossing-label sets in a periodic band is a separate geometric step.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def paperPacketCount (t : ℝ) : ℕ := ⌊t / 16⌋₊

def paperCutDimension (W : ℕ) (t : ℝ) : ℕ := (2 * W + 1) * paperPacketCount t

theorem paperPacketCount_lower {t : ℝ} (ht : 64 ≤ t) : t / 32 ≤ (paperPacketCount t : ℝ) := by
  have h := Nat.lt_floor_add_one (t / 16)
  change t / 16 < (paperPacketCount t : ℝ) + 1 at h
  linarith

theorem paperPacketCount_positive {t : ℝ} (ht : 64 ≤ t) : 0 < paperPacketCount t := by
  have h := paperPacketCount_lower ht
  have hp : (0 : ℝ) < (paperPacketCount t : ℝ) := by linarith
  exact_mod_cast hp

theorem paperCutDimension_admissible (W : ℕ) {t : ℝ} (ht : 64 ≤ t) :
    2 * W + 1 ≤ paperCutDimension W t := by
  have hM := paperPacketCount_positive ht
  dsimp [paperCutDimension]
  nlinarith

theorem slow_tail_packet_intensity_lower {K : ℕ} (hK : 0 < K) {t q : ℝ}
    (ht : 64 ≤ t) (hq : t ^ (-(1 / (2 * (K : ℝ)))) ≤ q) :
    Real.sqrt t / 32 ≤ (paperPacketCount t : ℝ) * q ^ K := by
  have ht0 : 0 < t := by linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hBase : 0 ≤ t ^ (-(1 / (2 * (K : ℝ)))) := Real.rpow_nonneg ht0.le _
  have hPower := pow_le_pow_left₀ hBase hq K
  have hEq : (t ^ (-(1 / (2 * (K : ℝ))))) ^ K = t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1
    field_simp
  rw [hEq] at hPower
  have hRoot : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hScalar : t / 32 * t ^ (-(1 / 2 : ℝ)) = Real.sqrt t / 32 := by
    rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
    field_simp
    nlinarith [Real.sq_sqrt ht0.le]
  calc
    _ = t / 32 * t ^ (-(1 / 2 : ℝ)) := hScalar.symm
    _ ≤ (paperPacketCount t : ℝ) * q ^ K := mul_le_mul (paperPacketCount_lower ht) hPower
      (Real.rpow_nonneg ht0.le _) (Nat.cast_nonneg _)

theorem independent_deep_packet_paper_scale_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : 64 ≤ t)
    (hq : t ^ (-(1 / (2 * (K : ℝ)))) ≤ (nearZeroTail μ t).toReal) :
    (Measure.pi (fun _ : Fin (paperPacketCount t) => Measure.pi (fun _ : Fin K => μ))).real
      (noDeepPacket (paperPacketCount t) K t) ≤ Real.exp (-Real.sqrt t / 32) := by
  apply (noDeepPacket_exponential_bound μ (paperPacketCount t) K t).trans
  apply Real.exp_le_exp.mpr
  have h := slow_tail_packet_intensity_lower hK ht hq
  linarith

theorem exists_arbitrarily_large_deep_packet_scale (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hNo : ¬ HasSomeNearZeroMoment μ) {W : ℕ} (hW : 0 < W) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ 64 ≤ t ∧ 2 * W + 1 ≤ paperCutDimension W t ∧
      (Measure.pi (fun _ : Fin (paperPacketCount t) =>
        Measure.pi (fun _ : Fin (crossingLabelCount W) => μ))).real
        (noDeepPacket (paperPacketCount t) (crossingLabelCount W) t) ≤ Real.exp (-Real.sqrt t / 32) := by
  have hK : 0 < crossingLabelCount W := by dsimp [crossingLabelCount]; positivity
  obtain ⟨t, hT, ht1, hq⟩ := tail_points_for_crossing_count μ hNo hK (max T 64)
  have ht : 64 ≤ t := (le_max_right _ _).trans hT
  exact ⟨t, (le_max_left _ _).trans hT, ht, paperCutDimension_admissible W ht,
    independent_deep_packet_paper_scale_bound μ hK ht hq.le⟩

end PeriodicBands
