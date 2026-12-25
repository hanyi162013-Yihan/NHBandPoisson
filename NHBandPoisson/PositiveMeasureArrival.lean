module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The first positive support location of a measure is a measurable
readout, recovered from its open intervals with rational endpoints. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def positiveMeasureArrival (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if μ (Ioo 0 (q:ℝ)) = 0 then ⊤ else ENNReal.ofReal (q:ℝ)

theorem measurable_positiveMeasureArrival : Measurable positiveMeasureArrival := by
  apply Measurable.iInf
  intro q
  exact Measurable.ite (measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioo) measurable_const)
    measurable_const measurable_const

theorem positiveMeasureArrival_lt_ofReal_iff (μ : Measure ℝ) (t : ℝ) :
    positiveMeasureArrival μ < ENNReal.ofReal t ↔ μ (Ioo 0 t) ≠ 0 := by
  by_cases ht : 0 < t
  · rw [positiveMeasureArrival,iInf_lt_iff]
    constructor
    · rintro ⟨q,hq⟩ hZero
      by_cases hQ : μ (Ioo 0 (q:ℝ)) = 0
      · rw [if_pos hQ] at hq
        exact (not_lt_of_ge le_top) hq
      · rw [if_neg hQ] at hq
        have hqt := (ENNReal.ofReal_lt_ofReal_iff ht).mp hq
        exact hQ (le_antisymm ((measure_mono (Ioo_subset_Ioo_right hqt.le)).trans_eq hZero) zero_le)
    · intro h
      let J := {q : ℚ // (q:ℝ) < t}
      have hUnion : (⋃ q : J, Ioo 0 ((q.val:ℚ):ℝ)) = Ioo 0 t := by
        ext x
        simp only [Set.mem_iUnion,Set.mem_Ioo]
        constructor
        · rintro ⟨q,hq₀,hxq⟩
          exact ⟨hq₀,hxq.trans q.property⟩
        · rintro ⟨hx₀,hxt⟩
          obtain ⟨q,hxq,hqt⟩ := exists_rat_btwn hxt
          exact ⟨⟨q,hqt⟩,hx₀,hxq⟩
      have hNot : ∃ q : J, μ (Ioo 0 (q.val:ℝ)) ≠ 0 := by
        by_contra! hAll
        exact h (hUnion ▸ measure_iUnion_null hAll)
      obtain ⟨q,hQ⟩ := hNot
      exact ⟨q.val,by rw [if_neg hQ]; exact (ENNReal.ofReal_lt_ofReal_iff ht).mpr q.property⟩
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt ht),Ioo_eq_empty (le_of_not_gt ht).not_gt]
    simp

theorem positiveMeasureArrival_lt_top_iff (μ : Measure ℝ) :
    positiveMeasureArrival μ < ∞ ↔ μ (Ioi 0) ≠ 0 := by
  rw [positiveMeasureArrival,iInf_lt_iff]
  constructor
  · rintro ⟨q,hq⟩ hZero
    have hSub : μ (Ioo 0 (q:ℝ)) = 0 :=
      le_antisymm ((measure_mono (fun _ hx ↦ hx.1)).trans_eq hZero) zero_le
    simpa only [if_pos hSub,lt_self_iff_false] using hq
  · intro h
    have hUnion : (⋃ n : ℕ, Ioo (0:ℝ) n) = Ioi 0 := by
      ext t
      simp only [mem_iUnion,mem_Ioo,mem_Ioi]
      constructor
      · rintro ⟨n,ht,_⟩
        exact ht
      · intro ht
        obtain ⟨n,hn⟩ := exists_nat_gt t
        exact ⟨n,ht,hn⟩
    have hNz : ∃ n : ℕ, μ (Ioo (0:ℝ) n) ≠ 0 := by
      by_contra! hAll
      exact h (hUnion ▸ measure_iUnion_null hAll)
    obtain ⟨n,hn⟩ := hNz
    refine ⟨n,?_⟩
    rw [Rat.cast_natCast,if_neg hn]
    exact ENNReal.ofReal_lt_top

end NHBandPoisson
