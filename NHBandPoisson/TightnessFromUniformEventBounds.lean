module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Real.Sqrt

/-! A uniform small-event comparison transfers tightness between
probability laws, with a vanishing additive error. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace NHBandPoisson

theorem isTightMeasureSet_range_of_eventually_measureReal_le_sqrt {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    [IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X]
    (P Q : ℕ → ProbabilityMeasure X)
    (hQ : IsTightMeasureSet (range fun n ↦ (Q n : Measure X))) {C : ℝ} (hC : 0 < C)
    (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ U : Set X, MeasurableSet U →
      (P n : Measure X).real U ≤ d n + C * Real.sqrt ((Q n : Measure X).real U)) :
    IsTightMeasureSet (range fun n ↦ (P n : Measure X)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hQ ⊢
  intro ε hε
  by_cases hεTop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun μ hμ ↦ hεTop ▸ le_top⟩
  let b := ε.toReal
  have hb : 0 < b := ENNReal.toReal_pos hε.ne' hεTop
  let a := (b / (2 * C)) ^ 2
  have ha : 0 < a := pow_pos (div_pos hb (by positivity)) 2
  obtain ⟨K, hK, hKQ⟩ := hQ (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha)
  have he : ∀ᶠ n in atTop, (P n : Measure X) Kᶜ ≤ ε := by
    filter_upwards [h, hd.eventually (Iio_mem_nhds (half_pos hb))] with n hn hdn
    have hQb : (Q n : Measure X).real Kᶜ ≤ a := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKQ _ (mem_range_self n))).trans_eq
        (ENNReal.toReal_ofReal ha.le)
    have hD : (P n : Measure X).real Kᶜ ≤ b := by
      have hR := (hn Kᶜ hK.isClosed.measurableSet.compl).trans
        (add_le_add hdn.le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQb) hC.le))
      refine hR.trans_eq ?_
      unfold a
      rw [Real.sqrt_sq (div_nonneg hb.le (by positivity))]
      field_simp [hC.ne']
      norm_num
    have hRE := ENNReal.ofReal_le_ofReal hD
    change ENNReal.ofReal (((P n : Measure X) Kᶜ).toReal) ≤ ENNReal.ofReal ε.toReal at hRE
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal hεTop] at hRE
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hEarly (n : Fin N) : ∃ K' : Set X, IsCompact K' ∧ (P n : Measure X) K'ᶜ ≤ ε := by
    have ht : IsTightMeasureSet {(P n : Measure X)} := isTightMeasureSet_singleton
    obtain ⟨K', hK', hP⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
    exact ⟨K', hK', hP _ (mem_singleton _)⟩
  choose K' hK' hMass using hEarly
  refine ⟨K ∪ ⋃ n : Fin N, K' n, hK.union (isCompact_iUnion hK'), ?_⟩
  rintro μ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hN n hn)
  · let i : Fin N := ⟨n, Nat.lt_of_not_ge hn⟩
    have hSub : K' i ⊆ K ∪ ⋃ j : Fin N, K' j := (subset_iUnion _ i).trans subset_union_right
    exact (measure_mono (compl_subset_compl.mpr hSub)).trans (hMass i)

end NHBandPoisson
