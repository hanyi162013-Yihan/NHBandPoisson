module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.Finset.Max

/-! On a countable label space, a probability law has finite sets
of positive-probability labels of arbitrarily large mass. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem exists_finset_positiveProb_compl_lt {K : Type*} [MeasurableSpace K]
    [Countable K] [MeasurableSingletonClass K] (ν : Measure K) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset K, ν.real (T : Set K)ᶜ < ε ∧ ∀ k ∈ T, 0 < ν.real {k} := by
  classical
  have hTotal : (∑' k : K, ν {k}) = 1 := by
    simpa only [Set.indicator_univ,measure_univ] using
      ν.tsum_indicator_apply_singleton univ MeasurableSet.univ
  rw [ENNReal.tsum_eq_iSup_sum] at hTotal
  have hCut : ENNReal.ofReal (1-ε) < 1 := by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (show 0 < (1:ℝ) by norm_num)]
    linarith
  obtain ⟨S,hS⟩ := lt_iSup_iff.mp (hTotal ▸ hCut)
  let T := S.filter fun k ↦ ν {k} ≠ 0
  have he : ν (T : Set K) = ∑ k ∈ S, ν {k} := by
    rw [← sum_measure_singleton,show T = S.filter (fun k ↦ ν {k} ≠ 0) from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hz : ν {k} = 0 <;> simp [hz]
  have hLarge : ENNReal.ofReal (1-ε) < ν (T : Set K) := he ▸ hS
  have hReal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top ν _)).mpr hLarge
  change (ENNReal.ofReal (1-ε)).toReal < ν.real (T : Set K) at hReal
  have hPos : 1-ε ≤ (ENNReal.ofReal (1-ε)).toReal := by
    by_cases hz : 0 ≤ 1-ε
    · exact le_of_eq (ENNReal.toReal_ofReal hz).symm
    · exact (lt_of_not_ge hz).le.trans ENNReal.toReal_nonneg
  refine ⟨T,?_,fun k hk ↦ ?_⟩
  · rw [probReal_compl_eq_one_sub T.finite_toSet.measurableSet]
    linarith only [hPos,hReal]
  · exact ENNReal.toReal_pos ((Finset.mem_filter.mp hk).2) (measure_ne_top ν _)

theorem exists_pos_le_all_finset_of_positive {K : Type*} (T : Finset K) (b : K → ℝ)
    (hPos : ∀ k ∈ T, 0 < b k) :
    ∃ c > 0, ∀ k ∈ T, c ≤ b k := by
  classical
  let S := insert (1:ℝ) (T.image b)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let c := S.min' hS
  have hC : c ∈ S := Finset.min'_mem _ _
  have hc : 0 < c := by
    rcases Finset.mem_insert.mp hC with h | h
    · rw [h]
      norm_num
    · obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact hPos k hk
  exact ⟨c,hc,fun k hk ↦ Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))⟩

end NHBandPoisson
