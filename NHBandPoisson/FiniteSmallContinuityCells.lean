module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Order.Disjointed

/-! A compact set is covered by finitely many disjoint small cells
with null boundaries for a chosen reference measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric TopologicalSpace Function
open scoped Topology

namespace NHBandPoisson

theorem exists_finite_smallContinuityCells {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0<ε) :
    ∃ n : ℕ,∃ C : Fin n→Set X,
      (∀ i,MeasurableSet (C i)) ∧ (∀ i,μ (frontier (C i))=0) ∧
        Pairwise (Disjoint on C) ∧ K⊆⋃ i,C i ∧
          ∀ i x y,x∈C i → y∈C i → dist x y≤ε := by
  classical
  have hRadius (x : K) : ∃ r∈Ioo (0:ℝ) (ε/2), μ (frontier (ball (x:X) r))=0 := by
    obtain ⟨r,hr,hNull⟩ := exists_null_frontier_thickening μ {(x:X)} (by positivity : 0<ε/2)
    exact ⟨r,hr,by simpa only [thickening_singleton] using hNull⟩
  choose r hr hNull using hRadius
  have hCover : K⊆⋃ x : K,ball (x:X) (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩).1⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover (fun x : K ↦ ball (x:X) (r x)) (fun _ ↦ isOpen_ball) hCover
  let n := Fintype.card T
  let e : Fin n ≃ T := (Fintype.equivFin T).symm
  let B (i : Fin n) := ball ((e i).val:X) (r (e i).val)
  have hCov : K⊆⋃ i,B i := by
    intro x hx
    obtain ⟨c,hc,hct⟩ := mem_iUnion₂.mp (hT hx)
    exact mem_iUnion.mpr ⟨e.symm ⟨c,hc⟩,by simpa only [B,Equiv.apply_symm_apply] using hct⟩
  let C := disjointed B
  have hMeas (i : Fin n) : MeasurableSet (C i) := by
    change MeasurableSet (disjointed B i)
    rw [disjointed_apply,Finset.sup_set_eq_biUnion]
    exact isOpen_ball.measurableSet.diff ((Finset.Iio i).measurableSet_biUnion (fun _ _ ↦ isOpen_ball.measurableSet))
  refine ⟨n,C,hMeas,?_,disjoint_disjointed B,?_,?_⟩
  · intro i
    have hU : μ (frontier (⋃ j∈Finset.Iio i,B j))=0 := by
      apply measure_mono_null (Finset.frontier_biUnion_subset _ _)
      exact (measure_biUnion_null_iff (Finset.Iio i).finite_toSet.countable).mpr
        (fun j _ ↦ hNull (e j).val)
    change μ (frontier (disjointed B i))=0
    rw [disjointed_apply,Finset.sup_set_eq_biUnion,sdiff_eq]
    apply measure_mono_null ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
    rw [frontier_compl]
    exact measure_union_null (hNull (e i).val) hU
  · change K⊆⋃ i,disjointed B i
    rw [iUnion_disjointed]
    exact hCov
  · intro i x y hx hy
    have hx' := disjointed_subset B i hx
    have hy' := disjointed_subset B i hy
    change dist x ((e i).val:X)<r (e i).val at hx'
    change dist y ((e i).val:X)<r (e i).val at hy'
    linarith only [dist_triangle_right x y ((e i).val:X),hx',hy',(hr (e i).val).2]

end NHBandPoisson
