module

public import NHBandPoisson.PositiveMeasureArrival
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Order.Compact

/-! For a locally finite counting measure, the measurable positive
arrival is the first actual point to the right of zero. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem exists_isLeast_positive_of_locallyFinite_count (S : Set ℝ)
    [IsLocallyFiniteMeasure (Measure.count.restrict S)]
    (hS : (Ioi (0:ℝ) ∩ S).Nonempty) : ∃ t, IsLeast (Ioi (0:ℝ) ∩ S) t := by
  obtain ⟨b,hb⟩ := hS
  let B := Ioc (0:ℝ) b ∩ S
  have hB : B.Finite := by
    apply Measure.count_apply_lt_top.mp
    have hFin : (Measure.count.restrict S) (Icc 0 b) < ∞ := isCompact_Icc.measure_lt_top
    rw [Measure.restrict_apply measurableSet_Icc] at hFin
    exact lt_of_le_of_lt (measure_mono (inter_subset_inter_left _ Ioc_subset_Icc_self)) hFin
  have hN : B.Nonempty := ⟨b,⟨⟨hb.1,le_rfl⟩,hb.2⟩⟩
  obtain ⟨t,ht⟩ := hB.isCompact.exists_isLeast hN
  refine ⟨t,⟨⟨ht.1.1.1,ht.1.2⟩,?_⟩⟩
  intro u hu
  by_cases hub : u ≤ b
  · exact ht.2 ⟨⟨hu.1,hub⟩,hu.2⟩
  · exact ht.1.1.2.trans (lt_of_not_ge hub).le

theorem positiveMeasureArrival_count_eq_of_isLeast {S : Set ℝ} {t : ℝ}
    (ht : IsLeast (Ioi (0:ℝ) ∩ S) t) :
    positiveMeasureArrival (Measure.count.restrict S) = ENNReal.ofReal t := by
  let μ := Measure.count.restrict S
  have hP : 0 < t := ht.1.1
  have hOne : μ {t} = 1 := by
    rw [show μ = Measure.count.restrict S from rfl,Measure.restrict_apply (measurableSet_singleton _),
      singleton_inter_of_mem ht.1.2,Measure.count_singleton]
  have hFin : positiveMeasureArrival μ < ∞ := (positiveMeasureArrival_lt_top_iff μ).mpr (fun h ↦
    one_ne_zero (hOne.symm.trans (le_antisymm ((measure_mono (singleton_subset_iff.mpr hP)).trans_eq h) zero_le)))
  apply le_antisymm
  · by_contra! hBad
    let u := (positiveMeasureArrival μ).toReal
    have hTu : t < u := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hFin.ne).mpr hBad
      rwa [ENNReal.toReal_ofReal hP.le] at h
    have hIn : t ∈ Ioo (0:ℝ) u := ⟨hP,hTu⟩
    have hNz : μ (Ioo 0 u) ≠ 0 := fun h ↦
      one_ne_zero (hOne.symm.trans (le_antisymm ((measure_mono (singleton_subset_iff.mpr hIn)).trans_eq h) zero_le))
    have hLt := (positiveMeasureArrival_lt_ofReal_iff μ u).mpr hNz
    rw [show ENNReal.ofReal u = positiveMeasureArrival μ from ENNReal.ofReal_toReal hFin.ne] at hLt
    exact (lt_irrefl _ hLt)
  · apply not_lt.mp
    intro hBad
    have hNz := (positiveMeasureArrival_lt_ofReal_iff μ t).mp hBad
    apply hNz
    rw [show μ = Measure.count.restrict S from rfl,Measure.restrict_apply measurableSet_Ioo]
    have hEmpty : Ioo 0 t ∩ S = ∅ := eq_empty_of_forall_notMem fun u hu ↦ (ht.2 ⟨hu.1.1,hu.2⟩).not_gt hu.1.2
    rw [hEmpty,measure_empty]

end NHBandPoisson
