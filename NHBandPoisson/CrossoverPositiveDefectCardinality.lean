module

public import NHBandPoisson.CrossoverPinnedDefectDisintegration

/-! The deleted terminal coordinate and the retained coordinates
account for all increments in the free array. -/

@[expose] public section

namespace NHBandPoisson

theorem card_crossoverPositiveDeleted_eq (n : ℕ) (D : Finset (Fin (n+1))) :
    (insert (Fin.last n) D).card = (D.erase (Fin.last n)).card+1 := by
  rw [← Finset.insert_erase (s := insert (Fin.last n) D) (Finset.mem_insert_self _ _),
    Finset.erase_insert_eq_erase,Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]

theorem card_crossoverPositiveDefect_free (n : ℕ) (D : Finset (Fin (n+1))) :
    (D.erase (Fin.last n)).card + Fintype.card {i : Fin (n+1) // i ∉ insert (Fin.last n) D} = n := by
  have h := Fintype.card_congr (crossoverPinnedDefectSiteEquiv D)
  simpa only [Fintype.card_fin,Fintype.card_sum,Fintype.card_coe] using h.symm

end NHBandPoisson
