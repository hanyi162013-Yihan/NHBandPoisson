module

public import NHBandPoisson.BulkGrowingCountNormalizedSwitchBridgeExtremePair
public import NHBandPoisson.UnitIntervalInverseProfile

/-! The switch locations in each matrix view define a monotone
empirical CDF and a measurable generalized inverse. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem bandSegmentTieTimes_subset_of_le {W L : ℕ} (s : ℝ) (z : ℂ)
    (A : BandMatrix W L) {a b : ℝ} (h : a ≤ b) :
    bandSegmentTieTimes s z a A ⊆ bandSegmentTieTimes s z b A :=
  inter_subset_inter_right _ (Ioo_subset_Ioo_right h)

theorem bandSegmentSwitchCountAtNat_pos_finite {W L : ℕ} {s : ℝ} {z : ℂ} {r : ℕ}
    {A : BandMatrix W L} {v : Bool} (h : 0 < bandSegmentSwitchCountAtNat s z r A v) :
    (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite := by
  apply finite_of_ncard_pos
  change 0 < ((bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).ncard:ℝ) at h
  exact_mod_cast h

def bandSwitchEmpiricalCDF {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (t : unitInterval) : unitInterval :=
  if h : 0 < bandSegmentSwitchCountAtNat s z r A v then
    ⟨((bandSegmentTieTimes s z ((t:ℝ)*(r:ℝ)) (cutPairView A v)).ncard:ℝ)/
        bandSegmentSwitchCountAtNat s z r A v,
      div_nonneg (Nat.cast_nonneg _) h.le,
      (div_le_one₀ h).mpr (by
        unfold bandSegmentSwitchCountAtNat
        exact_mod_cast ncard_le_ncard (bandSegmentTieTimes_subset_of_le s z (cutPairView A v)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg r)))
          (bandSegmentSwitchCountAtNat_pos_finite h))⟩
  else t

theorem monotone_bandSwitchEmpiricalCDF {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : Monotone (bandSwitchEmpiricalCDF s z r A v) := by
  intro t u htu
  unfold bandSwitchEmpiricalCDF
  split_ifs with h
  · apply div_le_div_of_nonneg_right _ h.le
    let B := cutPairView A v
    have hSub : bandSegmentTieTimes s z ((t:ℝ)*(r:ℝ)) B ⊆ bandSegmentTieTimes s z ((u:ℝ)*(r:ℝ)) B :=
      bandSegmentTieTimes_subset_of_le s z B (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg r))
    have hFin : (bandSegmentTieTimes s z ((u:ℝ)*(r:ℝ)) B).Finite :=
      (bandSegmentSwitchCountAtNat_pos_finite h).subset (bandSegmentTieTimes_subset_of_le s z B
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right u.2.2 (Nat.cast_nonneg r)))
    exact_mod_cast ncard_le_ncard hSub hFin
  · exact htu

theorem measurable_bandSwitchEmpiricalCDF {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (v : Bool) (t : unitInterval) :
    Measurable (fun A : BandMatrix W L ↦ bandSwitchEmpiricalCDF s z r A v t) := by
  have hN : Measurable (fun A : BandMatrix W L ↦ bandSegmentSwitchCountAtNat s z r A v) :=
    measurable_bandSegmentSwitchCountAtNat s z r v
  have hY := measurable_real_ncard_bandSegmentTieTimes (W:=W) (L:=L) s z ((t:ℝ)*(r:ℝ)) v
  have he : (fun A : BandMatrix W L ↦ (bandSwitchEmpiricalCDF s z r A v t:ℝ)) =
      fun A ↦ if 0 < bandSegmentSwitchCountAtNat s z r A v then
        ((bandSegmentTieTimes s z ((t:ℝ)*(r:ℝ)) (cutPairView A v)).ncard:ℝ)/
          bandSegmentSwitchCountAtNat s z r A v
      else (t:ℝ) := by
    funext A
    unfold bandSwitchEmpiricalCDF
    split_ifs <;> rfl
  have hm : Measurable (fun A : BandMatrix W L ↦ (bandSwitchEmpiricalCDF s z r A v t:ℝ)) := by
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const hN) (hY.div hN) measurable_const
  exact hm.subtype_mk

theorem bandSwitchEmpiricalCDF_discrepancy_eq {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (t : unitInterval) :
    Real.sqrt (bandSegmentSwitchCountAtNat s z r A v)*((bandSwitchEmpiricalCDF s z r A v t:ℝ)-(t:ℝ)) =
      bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t := by
  let N := bandSegmentSwitchCountAtNat s z r A v
  by_cases h : 0 < N
  · have hr : 0 < r := by
      by_contra! hr
      have hz : r = 0 := le_antisymm hr (Nat.zero_le r)
      change 0 < bandSegmentSwitchCountAtNat s z r A v at h
      simp [hz] at h
    rw [bandJointCountNormalizedRawSwitchBridgeProfile_eq s z A v t hr h]
    unfold bandSwitchEmpiricalCDF
    rw [dite_eq_left h]
  · have hN₀ : 0 ≤ N := Nat.cast_nonneg _
    have he : N = 0 := le_antisymm (le_of_not_gt h) hN₀
    rw [bandJointCountNormalizedRawSwitchBridgeProfile,bandSwitchCountRealRate]
    change Real.sqrt N*((bandSwitchEmpiricalCDF s z r A v t:ℝ)-(t:ℝ)) =
      (Real.sqrt (N/(r:ℝ)))⁻¹*bandJointRawSwitchBridgeProfile s z r A v t
    rw [he,zero_div,Real.sqrt_zero,inv_zero,zero_mul,zero_mul]

def bandSwitchEmpiricalQuantile {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (u : unitInterval) : unitInterval :=
  unitIntervalGeneralizedInverse (bandSwitchEmpiricalCDF s z r A v) u

theorem measurable_bandSwitchEmpiricalQuantile {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (v : Bool) (u : unitInterval) :
    Measurable (fun A : BandMatrix W L ↦ bandSwitchEmpiricalQuantile s z r A v u) :=
  measurable_unitIntervalGeneralizedInverse_of_dyadic_eval (fun A ↦ monotone_bandSwitchEmpiricalCDF s z r A v)
    (fun m i ↦ measurable_bandSwitchEmpiricalCDF s z r v (unitDyadicGrid m i)) u

def bandCountNormalizedSwitchQuantileDiscrepancy {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (u : unitInterval) : ℝ :=
  Real.sqrt (bandSegmentSwitchCountAtNat s z r A v)*((bandSwitchEmpiricalQuantile s z r A v u:ℝ)-(u:ℝ))

theorem measurable_bandCountNormalizedSwitchQuantileDiscrepancy {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (v : Bool) (u : unitInterval) :
    Measurable (fun A : BandMatrix W L ↦ bandCountNormalizedSwitchQuantileDiscrepancy s z r A v u) :=
  (Real.continuous_sqrt.measurable.comp (measurable_bandSegmentSwitchCountAtNat s z r v)).mul
    ((measurable_subtype_coe.comp (measurable_bandSwitchEmpiricalQuantile s z r v u)).sub_const _)

end NHBandPoisson
