module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-! Ranks in a finite family with strictly ordered values. -/

@[expose] public section

noncomputable section

open Function

namespace NHBandPoisson

open scoped Classical

def finiteStrictRank {I R : Type*} [Fintype I] [LT R] (f : I → R) (i : I) : ℕ :=
  Fintype.card {j : I // f j < f i}

theorem exists_equiv_finiteStrictRank {I R : Type*} [Fintype I] [LinearOrder R]
    (f : I → R) (hf : Injective f) :
    ∃ e : I ≃ Fin (Fintype.card I), ∀ i, (e i).val = finiteStrictRank f i := by
  classical
  let : LinearOrder I := LinearOrder.lift' f hf
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  refine ⟨e.toEquiv, fun i ↦ ?_⟩
  let d : {j : I // f j < f i} ≃ {j : Fin (Fintype.card I) // j < e i} :=
    Equiv.subtypeEquiv e.toEquiv (fun j ↦ show (f j < f i) ↔ e j < e i from e.lt_iff_lt.symm)
  have hCard := Fintype.card_congr d
  rw [Fintype.card_subtype (fun j : Fin (Fintype.card I) ↦ j < e i)] at hCard
  have he : Finset.univ.filter (fun j ↦ j < e i) = Finset.Iio (e i) := by ext j; simp
  rw [he, Fin.card_Iio] at hCard
  unfold finiteStrictRank
  convert hCard.symm using 1
  exact congrArg (fun F : Fintype {j : I // f j < f i} ↦ @Fintype.card _ F) (Subsingleton.elim _ _)

theorem finiteStrictRank_injective {I R : Type*} [Fintype I] [LinearOrder R]
    (f : I → R) (hf : Injective f) : Injective (finiteStrictRank f) := by
  obtain ⟨e, he⟩ := exists_equiv_finiteStrictRank f hf
  intro i j h
  apply e.injective
  exact Fin.ext (by rw [he i, he j, h])

theorem finiteStrictRank_lt_card {I R : Type*} [Fintype I] [LinearOrder R]
    (f : I → R) (hf : Injective f) (i : I) : finiteStrictRank f i < Fintype.card I := by
  obtain ⟨e, he⟩ := exists_equiv_finiteStrictRank f hf
  rw [← he]
  exact (e i).isLt

theorem exists_finiteStrictRank_eq {I R : Type*} [Fintype I] [LinearOrder R]
    (f : I → R) (hf : Injective f) {q : ℕ} (hq : q < Fintype.card I) :
    ∃ i, finiteStrictRank f i = q := by
  obtain ⟨e, he⟩ := exists_equiv_finiteStrictRank f hf
  let j : Fin (Fintype.card I) := ⟨q, hq⟩
  refine ⟨e.symm j, ?_⟩
  rw [← he, Equiv.apply_symm_apply]

theorem finiteStrictRank_lt_of_lt {I R : Type*} [Fintype I] [LinearOrder R]
    (f : I → R) {i j : I} (h : f i < f j) :
    finiteStrictRank f i < finiteStrictRank f j := by
  classical
  simp only [finiteStrictRank, Fintype.card_subtype]
  apply Finset.card_lt_card
  have hSub : (Finset.univ.filter (fun a ↦ f a < f i)) ⊆
      (Finset.univ.filter (fun a ↦ f a < f j)) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans h⟩
  exact (Finset.ssubset_iff_of_subset hSub).mpr ⟨i, by simp [h], by simp⟩

theorem finiteStrictRank_lt_iff {I R : Type*} [Fintype I] [LinearOrder R]
    (f : I → R) (hf : Injective f) (i j : I) :
    finiteStrictRank f i < finiteStrictRank f j ↔ f i < f j := by
  refine ⟨fun h ↦ ?_, finiteStrictRank_lt_of_lt f⟩
  rcases lt_trichotomy (f i) (f j) with hlt | he | hgt
  · exact hlt
  · exact (h.ne (congrArg (finiteStrictRank f) (hf he))).elim
  · exact (lt_asymm h (finiteStrictRank_lt_of_lt f hgt)).elim

end NHBandPoisson
