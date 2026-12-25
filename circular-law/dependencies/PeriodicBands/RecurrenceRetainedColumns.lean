module

public import PeriodicBands.SortedSelectionRank

/-! # Deleting the literal initial and terminal boundary columns leaves exactly n recurrence columns and retains the full interior interval -/

@[expose] public section
noncomputable section
open Set.powersetCard
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def recurrenceInitialColumnEmbedding (n d : ℕ) : Fin d ↪ Fin (n + d) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (fun k : Fin (n + d) => k.val) h)⟩

def recurrenceTerminalColumnEmbedding (n d : ℕ) : Fin d ↪ Fin (n + d) :=
  ⟨fun i => ⟨n + i.val, by omega⟩, fun i j h => Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩

def recurrenceBoundaryDeletedColumns {m r : ℕ} (n d : ℕ)
    (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r) : Finset (Fin (n + d)) :=
  I.val.map (recurrenceInitialColumnEmbedding n d) ∪ J.val.map (recurrenceTerminalColumnEmbedding n d)

theorem recurrence_boundary_deleted_disjoint {n d m r : ℕ} (hLength : d ≤ n)
    (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r) :
    Disjoint (I.val.map (recurrenceInitialColumnEmbedding n d))
      (J.val.map (recurrenceTerminalColumnEmbedding n d)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hpI hpJ
  obtain ⟨i, hi, hpi⟩ := Finset.mem_map.mp hpI
  obtain ⟨j, hj, hpj⟩ := Finset.mem_map.mp hpJ
  have h := congrArg Fin.val (hpi.trans hpj.symm)
  change i.val = n + j.val at h
  have hiLt := i.isLt
  omega

theorem recurrence_boundary_deleted_card {n d m r : ℕ} (hLength : d ≤ n)
    (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r) :
    (recurrenceBoundaryDeletedColumns n d I J).card = m + r := by
  rw [recurrenceBoundaryDeletedColumns, Finset.card_union_of_disjoint (recurrence_boundary_deleted_disjoint hLength I J),
    Finset.card_map, Finset.card_map, I.prop, J.prop]

def recurrenceRetainedColumns {n d m r : ℕ} (hLength : d ≤ n) (hSize : m + r = d)
    (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r) : Set.powersetCard (Fin (n + d)) n :=
  ⟨(recurrenceBoundaryDeletedColumns n d I J)ᶜ, by
    change ((recurrenceBoundaryDeletedColumns n d I J)ᶜ).card = n
    rw [Finset.card_compl, Fintype.card_fin, recurrence_boundary_deleted_card hLength I J, hSize]
    omega⟩

theorem recurrence_retained_interior {n d m r : ℕ} (hLength : d ≤ n) (hSize : m + r = d)
    (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r)
    (p : Fin (n + d)) (hpD : d ≤ p.val) (hpN : p.val < n) :
    p ∈ recurrenceRetainedColumns hLength hSize I J := by
  classical
  change p ∈ (recurrenceBoundaryDeletedColumns n d I J)ᶜ
  rw [Finset.mem_compl]
  intro hp
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨i, hi, hpi⟩ := Finset.mem_map.mp hp
    have h := congrArg Fin.val hpi
    change i.val = p.val at h
    have hiLt := i.isLt
    omega
  · obtain ⟨j, hj, hpj⟩ := Finset.mem_map.mp hp
    have h := congrArg Fin.val hpj
    change n + j.val = p.val at h
    omega

end PeriodicBands
