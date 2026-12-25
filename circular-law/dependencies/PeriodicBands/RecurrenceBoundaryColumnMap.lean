module

public import PeriodicBands.ColumnPartitionEquiv

/-! # The literal coordinate boundary rows enumerate exactly the deleted recurrence columns -/

@[expose] public section
noncomputable section
open Set.powersetCard
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def recurrenceBoundaryColumnMap {n d m r : ℕ} (e : Fin d ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r) : Fin d → Fin (n + d) :=
  fun i => Sum.elim (fun k => recurrenceInitialColumnEmbedding n d (ofFinEmbEquiv.symm I k))
    (fun k => recurrenceTerminalColumnEmbedding n d (ofFinEmbEquiv.symm J k)) (e i)

theorem recurrence_boundary_column_map_range {n d m r : ℕ} (e : Fin d ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r) (p : Fin (n + d)) :
    (∃ i, recurrenceBoundaryColumnMap e I J i = p) ↔ p ∈ recurrenceBoundaryDeletedColumns n d I J := by
  constructor
  · rintro ⟨i, rfl⟩
    unfold recurrenceBoundaryColumnMap
    cases h : e i with
    | inl k =>
      apply Finset.mem_union_left
      apply Finset.mem_map.mpr
      refine ⟨ofFinEmbEquiv.symm I k, ?_, rfl⟩
      exact (mem_range_ofFinEmbEquiv_symm_iff_mem I _).mp ⟨k, rfl⟩
    | inr k =>
      apply Finset.mem_union_right
      apply Finset.mem_map.mpr
      refine ⟨ofFinEmbEquiv.symm J k, ?_, rfl⟩
      exact (mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨k, rfl⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨j, hj, hjp⟩ := Finset.mem_map.mp hp
      obtain ⟨k, hk⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem I j).mpr hj
      refine ⟨e.symm (Sum.inl k), ?_⟩
      simpa only [recurrenceBoundaryColumnMap, Equiv.apply_symm_apply, Sum.elim_inl, hk] using hjp
    · obtain ⟨j, hj, hjp⟩ := Finset.mem_map.mp hp
      obtain ⟨k, hk⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J j).mpr hj
      refine ⟨e.symm (Sum.inr k), ?_⟩
      simpa only [recurrenceBoundaryColumnMap, Equiv.apply_symm_apply, Sum.elim_inr, hk] using hjp

theorem recurrence_boundary_column_map_injective {n d m r : ℕ} (hLength : d ≤ n)
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r) :
    Function.Injective (recurrenceBoundaryColumnMap (n := n) e I J) := by
  intro i j hij
  apply e.injective
  unfold recurrenceBoundaryColumnMap at hij
  cases hi : e i with
  | inl a =>
    cases hj : e j with
    | inl b =>
      rw [hi, hj] at hij
      exact congrArg Sum.inl ((ofFinEmbEquiv.symm I).injective ((recurrenceInitialColumnEmbedding n d).injective hij))
    | inr b =>
      rw [hi, hj] at hij
      have hVal := congrArg (fun p : Fin (n + d) => p.val) hij
      change (ofFinEmbEquiv.symm I a).val = n + (ofFinEmbEquiv.symm J b).val at hVal
      have hLt := (ofFinEmbEquiv.symm I a).isLt
      omega
  | inr a =>
    cases hj : e j with
    | inl b =>
      rw [hi, hj] at hij
      have hVal := congrArg (fun p : Fin (n + d) => p.val) hij
      change n + (ofFinEmbEquiv.symm J a).val = (ofFinEmbEquiv.symm I b).val at hVal
      have hLt := (ofFinEmbEquiv.symm I b).isLt
      omega
    | inr b =>
      rw [hi, hj] at hij
      exact congrArg Sum.inr ((ofFinEmbEquiv.symm J).injective ((recurrenceTerminalColumnEmbedding n d).injective hij))

end PeriodicBands
