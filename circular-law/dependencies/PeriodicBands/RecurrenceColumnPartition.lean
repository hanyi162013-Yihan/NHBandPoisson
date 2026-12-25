module

public import PeriodicBands.RecurrenceBoundaryColumnMap

/-! # The deleted boundary columns and the sorted retained columns give the literal recurrence-column partition -/

@[expose] public section
noncomputable section
open Set.powersetCard
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem recurrence_boundary_retained_columns_disjoint {n d m r : ℕ} (hLength : d ≤ n) (hSize : m + r = d)
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r)
    (i : Fin d) (j : Fin n) :
    recurrenceBoundaryColumnMap e I J i ≠ ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J) j := by
  intro hij
  have hi : recurrenceBoundaryColumnMap (n := n) e I J i ∈ recurrenceBoundaryDeletedColumns n d I J :=
    (recurrence_boundary_column_map_range (n := n) e I J _).mp ⟨i, rfl⟩
  have hj := (mem_range_ofFinEmbEquiv_symm_iff_mem (recurrenceRetainedColumns hLength hSize I J) _).mp ⟨j, rfl⟩
  change ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J) j ∈
    (recurrenceBoundaryDeletedColumns n d I J)ᶜ at hj
  rw [Finset.mem_compl] at hj
  exact hj (hij ▸ hi)

theorem recurrence_boundary_retained_columns_cover {n d m r : ℕ} (hLength : d ≤ n) (hSize : m + r = d)
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r)
    (p : Fin (n + d)) :
    (∃ i, recurrenceBoundaryColumnMap e I J i = p) ∨
      ∃ j, ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J) j = p := by
  by_cases hp : p ∈ recurrenceBoundaryDeletedColumns n d I J
  · exact Or.inl ((recurrence_boundary_column_map_range e I J p).mpr hp)
  · apply Or.inr
    apply (mem_range_ofFinEmbEquiv_symm_iff_mem (recurrenceRetainedColumns hLength hSize I J) p).mpr
    exact Finset.mem_compl.mpr hp

def recurrenceColumnPartition {n d m r : ℕ} (hLength : d ≤ n) (hSize : m + r = d)
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r) :
    (Fin d ⊕ Fin n) ≃ Fin (n + d) :=
  columnPartitionEquiv (recurrenceBoundaryColumnMap e I J)
    (ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J))
    (recurrence_boundary_column_map_injective hLength e I J)
    (ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J)).injective
    (recurrence_boundary_retained_columns_disjoint hLength hSize e I J)
    (recurrence_boundary_retained_columns_cover hLength hSize e I J)

theorem recurrence_column_partition_boundary {n d m r : ℕ} (hLength : d ≤ n) (hSize : m + r = d)
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r)
    (i : Fin d) :
    recurrenceColumnPartition hLength hSize e I J (Sum.inl i) = recurrenceBoundaryColumnMap e I J i := rfl

theorem recurrence_column_partition_retained {n d m r : ℕ} (hLength : d ≤ n) (hSize : m + r = d)
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r)
    (j : Fin n) :
    recurrenceColumnPartition hLength hSize e I J (Sum.inr j) =
      ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J) j := rfl

end PeriodicBands
