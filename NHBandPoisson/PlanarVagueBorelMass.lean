module

public import NHBandPoisson.PlanarVagueBorelWindowMass

/-! The extended mass of any Borel set is measurable on the vague
configuration space, including on unbounded sets. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarVagueMeasure

theorem measurable_borelMass {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (fun p : PlanarVagueMeasure ↦ p.measure B) := by
  let K (n : ℕ) := closedBall (0:ℂ) (n:ℝ)
  let m (n : ℕ) (p : PlanarVagueMeasure) := (p.measure.restrict (K n)) B
  have hm (n : ℕ) : Measurable (m n) :=
    (Measure.measurable_coe hB).comp (measurable_restrict_compact (isCompact_closedBall _ _))
  have hMono : Monotone (fun n ↦ B ∩ K n) :=
    fun _ _ h ↦ inter_subset_inter_right _ (closedBall_subset_closedBall (by exact_mod_cast h))
  have he (p : PlanarVagueMeasure) : (⨆ n, m n p) = p.measure B := by
    simp_rw [m,Measure.restrict_apply hB]
    rw [← hMono.measure_iUnion,Metric.iUnion_inter_closedBall_nat]
  rw [← funext he]
  exact Measurable.iSup hm

end NHBandPoisson.PlanarVagueMeasure
