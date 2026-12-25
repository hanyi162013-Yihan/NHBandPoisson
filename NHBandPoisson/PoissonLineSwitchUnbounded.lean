module

public import NHBandPoisson.PoissonLineSwitchDependence

/-! The stationary switch process has infinitely many points in both
directions almost surely. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem law_poissonLineSwitchCount_zero_of_has_longIntervals {B : Set ℝ}
    (hB : ∀ r > (0 : ℝ), ∃ a, Ioo a (a+r) ⊆ B) :
    law {p | poissonLineSwitchCount B p = 0} = 0 := by
  let E := {p | poissonLineSwitchCount B p = 0}
  have hBound : ∀ᶠ r : ℝ in atTop, law.real E ≤ nearestAtomDistanceProbability r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    obtain ⟨a,hA⟩ := hB r hr
    have hAbr : a < a+r := lt_add_of_pos_right _ hr
    let F := {p | poissonLineSwitchCount (Ioo a (a+r)) p = 0}
    have hEF : E ⊆ F := fun p hp ↦ le_antisymm ((measure_mono hA).trans_eq hp) bot_le
    have hF : law F = law {p | segmentNearestSwitchInteger (a : ℂ) ((a+r : ℝ) : ℂ) p = 0} := by
      apply measure_congr
      filter_upwards [ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger hAbr] with p hp
      change (poissonLineSwitchCount (Ioo a (a+r)) p = 0) = _
      rw [hp, Nat.cast_eq_zero]
    calc
      law.real E ≤ law.real F := measureReal_mono hEF
      _ = nearestAtomDistanceProbability r := by
        rw [measureReal_def,hF,← measureReal_def,real_segmentNearestSwitchInteger_zero,
          dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,show a-(a+r) = -r by ring,
          norm_neg,Real.norm_of_nonneg hr.le]
  exact (measureReal_eq_zero_iff (μ := law) (s := E)).mp
    (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_nearestAtomDistanceProbability_zero_atTop hBound) measureReal_nonneg)

theorem ae_poissonLineSwitchCount_Ioi_ne_zero (a : ℝ) :
    ∀ᵐ p ∂law, poissonLineSwitchCount (Ioi a) p ≠ 0 := by
  rw [ae_iff]
  change law {p | ¬poissonLineSwitchCount (Ioi a) p ≠ 0} = 0
  simpa only [not_not] using law_poissonLineSwitchCount_zero_of_has_longIntervals
    (B := Ioi a) (fun r _ ↦ ⟨a, fun _ ht ↦ ht.1⟩)

theorem ae_poissonLineSwitchCount_Iio_ne_zero (a : ℝ) :
    ∀ᵐ p ∂law, poissonLineSwitchCount (Iio a) p ≠ 0 := by
  rw [ae_iff]
  change law {p | ¬poissonLineSwitchCount (Iio a) p ≠ 0} = 0
  simpa only [not_not] using law_poissonLineSwitchCount_zero_of_has_longIntervals
    (B := Iio a) (fun r _ ↦ ⟨a-r, fun t ht ↦ by
      change t < a
      simpa only [sub_add_cancel] using ht.2⟩)

theorem ae_poissonLineSwitchCount_Ioi_eq_top (a : ℝ) :
    ∀ᵐ p ∂law, poissonLineSwitchCount (Ioi a) p = ∞ := by
  have hAll : ∀ᵐ p ∂law, ∀ n : ℕ, poissonLineSwitchCount (Ioi (a+n)) p ≠ 0 :=
    ae_all_iff.mpr fun n ↦ ae_poissonLineSwitchCount_Ioi_ne_zero (a+n)
  filter_upwards [hAll,ae_poissonLineSwitchObservation_measure_eq_count] with p hAll hp
  let K := nearestTieTimes (radialSpectralPoint p)
  change _ = Measure.count.restrict K at hp
  change (poissonLineSwitchObservation p).measure (Ioi a) = ∞
  rw [hp,Measure.restrict_apply measurableSet_Ioi,Measure.count_apply_eq_top]
  intro hFin
  obtain ⟨M,hM⟩ := hFin.bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (M-a)
  have he : Ioi (a+n) ∩ K = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,hK⟩
    have hta : a < t := (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans_lt ht
    have hBound := hM (show t ∈ Ioi a ∩ K from ⟨hta,hK⟩)
    linarith [show a+(n:ℝ) < t from ht]
  apply hAll n
  change (poissonLineSwitchObservation p).measure (Ioi (a+n)) = 0
  rw [hp,Measure.restrict_apply measurableSet_Ioi,he,measure_empty]

theorem ae_poissonLineSwitchCount_Iio_eq_top (a : ℝ) :
    ∀ᵐ p ∂law, poissonLineSwitchCount (Iio a) p = ∞ := by
  have hAll : ∀ᵐ p ∂law, ∀ n : ℕ, poissonLineSwitchCount (Iio (a-n)) p ≠ 0 :=
    ae_all_iff.mpr fun n ↦ ae_poissonLineSwitchCount_Iio_ne_zero (a-n)
  filter_upwards [hAll,ae_poissonLineSwitchObservation_measure_eq_count] with p hAll hp
  let K := nearestTieTimes (radialSpectralPoint p)
  change _ = Measure.count.restrict K at hp
  change (poissonLineSwitchObservation p).measure (Iio a) = ∞
  rw [hp,Measure.restrict_apply measurableSet_Iio,Measure.count_apply_eq_top]
  intro hFin
  obtain ⟨M,hM⟩ := hFin.bddBelow
  obtain ⟨n,hn⟩ := exists_nat_gt (a-M)
  have he : Iio (a-n) ∩ K = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,hK⟩
    have hta : t < a := ht.trans_le (sub_le_self _ (Nat.cast_nonneg n))
    have hBound := hM (show t ∈ Iio a ∩ K from ⟨hta,hK⟩)
    linarith [show t < a-(n:ℝ) from ht]
  apply hAll n
  change (poissonLineSwitchObservation p).measure (Iio (a-n)) = 0
  rw [hp,Measure.restrict_apply measurableSet_Iio,he,measure_empty]

end NHBandPoisson.PlanarPoissonSample
