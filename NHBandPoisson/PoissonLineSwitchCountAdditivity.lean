module

public import NHBandPoisson.PoissonLineSwitchUnitCounts

/-! The counts on unit intervals add up exactly, almost surely,
because the switch process puts no mass on integer boundaries. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_poissonLineSwitchCount_singleton_zero (a : ℝ) :
    ∀ᵐ p ∂law, poissonLineSwitchCount {a} p = 0 := by
  filter_upwards [ae_poissonLineSwitchObservation_measure_eq_count,
    ae_distinct_radialSpectralPoint_distances (a : ℂ)] with p hp hD
  have he : ({a} : Set ℝ) ∩ nearestTieTimes (radialSpectralPoint p) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨rfl,⟨i,j,hij,_,hEq⟩⟩
    exact hij (hD hEq)
  change (poissonLineSwitchObservation p).measure {a} = 0
  rw [hp,Measure.restrict_apply (measurableSet_singleton a),he,measure_empty]

theorem ae_poissonUnitSwitchCount_coe (a : ℝ) :
    ∀ᵐ p ∂law, (poissonUnitSwitchCount a p : ℝ≥0∞) = poissonLineSwitchCount (Ioo a (a+1)) p := by
  filter_upwards [ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger (show a < a+1 by linarith),
    ae_poissonUnitSwitchCount_eq_segmentNearestSwitchInteger a] with p hC hN
  rw [hC,hN]

theorem ae_poissonLineSwitchCount_Ioo_nat_eq_sum_unit :
    ∀ᵐ p ∂law, ∀ n : ℕ, poissonLineSwitchCount (Ioo 0 (n:ℝ)) p =
      ∑ j ∈ Finset.range n, (poissonUnitSwitchCount (j:ℝ) p : ℝ≥0∞) := by
  have hBoundary := ae_all_iff.mpr (fun j : ℕ ↦ ae_poissonLineSwitchCount_singleton_zero (j:ℝ))
  have hUnit := ae_all_iff.mpr (fun j : ℕ ↦ ae_poissonUnitSwitchCount_coe (j:ℝ))
  filter_upwards [hBoundary,hUnit] with p hBoundary hUnit
  let M := (poissonLineSwitchObservation p).measure
  have hOpen (a : ℝ) (j : ℕ) : M (Ioc a (j:ℝ)) = M (Ioo a (j:ℝ)) := by
    by_cases h : a < (j:ℝ)
    · rw [← Ioo_union_right h,measure_union (by simp) (measurableSet_singleton _)]
      change M (Ioo a (j:ℝ)) + poissonLineSwitchCount {(j:ℝ)} p = _
      rw [hBoundary,add_zero]
    · rw [Ioc_eq_Ioo_same_iff.mpr h]
  intro n
  induction n with
  | zero => simp [poissonLineSwitchCount]
  | succ n ih =>
    change M (Ioo 0 (n+1:ℕ)) = _
    rw [← hOpen 0 (n+1),← Ioc_union_Ioc_eq_Ioc (show (0:ℝ) ≤ n by positivity)
      (show (n:ℝ) ≤ (n+1:ℕ) by exact_mod_cast n.le_succ),
      measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      hOpen 0 n,hOpen (n:ℝ) (n+1),Finset.sum_range_succ]
    change M (Ioo 0 (n:ℝ)) = _ at ih
    rw [ih,Nat.cast_add,Nat.cast_one,hUnit n]
    rfl

theorem ae_poissonLocalLineSwitchMeasure_univ_eq_unit (a : ℝ) :
    ∀ᵐ p ∂law, poissonLocalLineSwitchMeasure a 1 p univ = (poissonUnitSwitchCount a p : ℝ≥0∞) := by
  filter_upwards [ae_poissonUnitSwitchCount_coe a] with p hp
  rw [poissonLocalLineSwitchMeasure,Measure.restrict_apply_univ]
  exact hp.symm

end NHBandPoisson.PlanarPoissonSample
