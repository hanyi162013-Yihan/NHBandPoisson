module

public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Order.Interval.Finset.Fin

/-! # The rank of an ordered retained column is its exact number of retained predecessors -/

@[expose] public section
noncomputable section
open Set.powersetCard
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem sorted_selection_predecessor_card {n M : ℕ}
    (S : Set.powersetCard (Fin M) n) (i : Fin n) :
    (S.val.filter (fun j => j < ofFinEmbEquiv.symm S i)).card = i.val := by
  classical
  let f := ofFinEmbEquiv.symm S
  have hSet : S.val.filter (fun j => j < f i) = (Finset.Iio i).map f.toEmbedding := by
    ext j
    constructor
    · intro hj
      obtain ⟨hjS, hji⟩ := Finset.mem_filter.mp hj
      have hjRange : j ∈ Set.range f := (mem_range_ofFinEmbEquiv_symm_iff_mem S j).mpr hjS
      obtain ⟨k, rfl⟩ := hjRange
      exact Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr (f.lt_iff_lt.mp hji), rfl⟩
    · intro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      apply Finset.mem_filter.mpr
      exact ⟨(mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨k, rfl⟩,
        f.strictMono (Finset.mem_Iio.mp hk)⟩
  change (S.val.filter (fun j => j < f i)).card = i.val
  rw [hSet, Finset.card_map, Fin.card_Iio]

theorem sorted_selection_rank_identification {n M : ℕ}
    (S : Set.powersetCard (Fin M) n) (p : Fin M) (hp : p ∈ S)
    (i : Fin n) (hRank : (S.val.filter (fun j => j < p)).card = i.val) :
    ofFinEmbEquiv.symm S i = p := by
  obtain ⟨k, hk⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem S p).mpr hp
  have hCard := sorted_selection_predecessor_card S k
  rw [hk] at hCard
  have hki : k = i := Fin.ext (hCard.symm.trans hRank)
  simpa only [hki] using hk

end PeriodicBands
