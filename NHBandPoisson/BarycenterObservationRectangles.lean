module

public import NHBandPoisson.PhysicalBarycenterConditionedCountVariation

/-! Rectangles in the orientation, spectrum and location coordinates
satisfy the joint count criterion when their coordinate boundaries
are null. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def barycenterRectangle (b : Bool) (S : Set ℂ) (T : Set ℝ) : Set OrientedBarycenterPoint :=
  {b} ×ˢ (S ×ˢ T)

theorem measurableSet_barycenterRectangle (b : Bool) {S : Set ℂ} {T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasurableSet (barycenterRectangle b S T) :=
  (measurableSet_singleton b).prod (hS.prod hT)

theorem boundedWindowBarycenterPositionLaw_rectangle_frontier_null
    {B : Set ℂ} (hBb : Bornology.IsBounded B) (hArea : 0<(volume : Measure ℂ).real B)
    {S : Set ℂ} (hS : (volume : Measure ℂ) (frontier S)=0)
    {T : Set ℝ} (hT : uniformBlockLocationLaw (frontier T)=0) (b b' : Bool) :
    (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ)) {x | (b',x)∈frontier (barycenterRectangle b S T)}=0 := by
  let σ := (volume : Measure ℂ).restrict B
  let π := FinitePlanarPoisson.positions σ
  let τ := uniformBlockLocationLaw
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  have hσ : σ univ≠0 := by
    intro hz
    apply hArea.ne'
    rw [measureReal_def,← Measure.restrict_apply_univ,hz,ENNReal.toReal_zero]
  have hπ : π (frontier S)=0 := by
    unfold π FinitePlanarPoisson.positions
    rw [ite_eq_right hσ,Measure.smul_apply,smul_eq_mul]
    have h₀ : σ (frontier S)=0 := by
      unfold σ
      rw [Measure.restrict_apply isClosed_frontier.measurableSet]
      exact measure_mono_null inter_subset_left hS
    rw [h₀,mul_zero]
  have hP : (π.prod τ) (frontier (S×ˢT))=0 := by
    rw [frontier_prod_eq]
    apply measure_union_null
    · rw [Measure.prod_prod,hT,mul_zero]
    · rw [Measure.prod_prod,hπ,zero_mul]
  have hEmpty : frontier ({b}:Set Bool)=∅ :=
    (show IsClopen ({b}:Set Bool) from ⟨isClosed_singleton,isOpen_discrete _⟩).frontier_eq
  unfold barycenterRectangle
  rw [frontier_prod_eq,isClosed_singleton.closure_eq,hEmpty,empty_prod,union_empty]
  change (π.prod τ) {x | (b',x)∈({b}:Set Bool)×ˢfrontier (S×ˢT)}=0
  exact measure_mono_null (fun _ hx ↦ hx.2) hP

end NHBandPoisson
