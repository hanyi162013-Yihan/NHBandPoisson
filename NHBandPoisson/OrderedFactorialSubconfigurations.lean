module

public import NHBandPoisson.WindowFactorialDensities
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Sort

/-! Each subconfiguration of size `k` occurs `k!` times in the
sum over ordered injective label selections. -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

private def embeddingSupport {n k : ℕ} (e : Fin k ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map e

private def embeddingSupportEquiv {n k : ℕ} (s : Finset (Fin n)) :
    {e : Fin k ↪ Fin n // embeddingSupport e = s} ≃ (Fin k ≃ s) where
  toFun e := Equiv.ofBijective
    (fun i ↦ ⟨e.val i, by
      have h : e.val i ∈ embeddingSupport e.val :=
        Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact (congrArg (fun s' ↦ e.val i ∈ s') e.property).mp h⟩)
    ⟨fun _ _ h ↦ e.val.injective (congrArg Subtype.val h), fun j ↦ by
      have hj : j.val ∈ embeddingSupport e.val := by rw [e.property]; exact j.property
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hj
      exact ⟨i,Subtype.ext hi⟩⟩
  invFun e := ⟨⟨fun i ↦ (e i).val,fun _ _ h ↦ e.injective (Subtype.ext h)⟩, by
    ext j
    simp only [embeddingSupport,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hj
      exact ⟨e.symm ⟨j,hj⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  left_inv e := Subtype.ext (Embedding.ext_iff.mpr fun _ ↦ rfl)
  right_inv e := Equiv.ext fun _ ↦ rfl

private theorem card_embeddingSupportFiber {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    (Finset.univ.filter (fun e : Fin k ↪ Fin n ↦ embeddingSupport e = s)).card = k.factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (embeddingSupportEquiv s),
    Fintype.card_equiv (s.equivFinOfCardEq hs).symm, Fintype.card_fin]

private theorem list_ofFn_embedding_perm_sort {n k : ℕ} (e : Fin k ↪ Fin n) :
    (List.ofFn e).Perm ((embeddingSupport e).sort (· ≤ ·)) := by
  have hList : List.ofFn e = (List.finRange k).map e := by
    rw [List.finRange,List.map_ofFn]
    rfl
  apply (List.perm_ext_iff_of_nodup (hList.symm ▸ (List.nodup_finRange k).map e.injective)
    ((embeddingSupport e).sort_nodup (· ≤ ·))).mpr
  intro i
  simp [hList,embeddingSupport]

set_option maxHeartbeats 1800000 in
theorem sum_embeddings_eq_factorial_mul_sublistsLen {X : Type*} {n k : ℕ}
    (x : Fin n → X) (f : List X → ℝ) (hf : ∀ l t, l.Perm t → f l = f t) :
    (∑ e : Fin k ↪ Fin n, f (List.ofFn (x ∘ e))) =
      (k.factorial:ℝ) * ((((List.ofFn x).sublistsLen k).map f).sum) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  let g (s : Finset (Fin n)) := f ((s.sort (· ≤ ·)).map x)
  have hSupp (e : Fin k ↪ Fin n) : embeddingSupport e ∈ S := by
    simp [S,embeddingSupport]
  have hFiber (s : Finset (Fin n)) (hs : s ∈ S) :
      (∑ e ∈ Finset.univ.filter (fun e : Fin k ↪ Fin n ↦ embeddingSupport e = s),
        f (List.ofFn (x ∘ e))) = (k.factorial:ℝ) * g s := by
    have hCard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hSame (e : Fin k ↪ Fin n) (he : e ∈ Finset.univ.filter (fun e ↦ embeddingSupport e = s)) :
        f (List.ofFn (x ∘ e)) = g s := by
      have he' := (Finset.mem_filter.mp he).2
      rw [← List.map_ofFn]
      exact hf _ _ ((list_ofFn_embedding_perm_sort e).map x |> fun h ↦ he' ▸ h)
    rw [Finset.sum_congr rfl hSame,Finset.sum_const,card_embeddingSupportFiber s hCard,nsmul_eq_mul]
  have hSort (s : Finset (Fin n)) (hs : s ∈ S) :
      s.sort (· ≤ ·) ∈ (List.finRange n).sublistsLen k := by
    have hSub : (s.sort (· ≤ ·)).Sublist (List.finRange n) :=
      List.sublist_of_subperm_of_pairwise
        (List.subperm_of_subset (s.sort_nodup (· ≤ ·)) (fun i _ ↦ List.mem_finRange i))
        (r := (· < ·)) s.sortedLT_sort.pairwise (List.sortedLT_finRange n).pairwise
    exact List.mem_sublistsLen.mpr ⟨hSub,(s.length_sort _).trans (Finset.mem_powersetCard.mp hs).2⟩
  have hWords (l : List (Fin n)) (hl : l ∈ (List.finRange n).sublistsLen k) :
      l.toFinset ∈ S ∧ l.toFinset.sort (· ≤ ·) = l := by
    have h := List.mem_sublistsLen.mp hl
    have hSort := (List.sortedLT_finRange n).pairwise.sublist h.1
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(List.toFinset_card_of_nodup hSort.nodup).trans h.2⟩,?_⟩
    exact l.toFinset.sortedLT_sort.pairwise.eq_of_mem_iff hSort (by simp)
  have hEnumerate : (∑ s ∈ S, g s) =
      (((List.finRange n).sublistsLen k).map (fun l ↦ f (l.map x))).sum := by
    rw [← List.sum_toFinset _ (List.nodup_sublistsLen k (List.nodup_finRange n))]
    symm
    apply Finset.sum_bij (fun l _ ↦ l.toFinset)
    · exact fun l hl ↦ (hWords l (List.mem_toFinset.mp hl)).1
    · intro l hl t ht heq
      rw [← (hWords l (List.mem_toFinset.mp hl)).2,← (hWords t (List.mem_toFinset.mp ht)).2,heq]
    · exact fun s hs ↦ ⟨s.sort (· ≤ ·),List.mem_toFinset.mpr (hSort s hs),Finset.sort_toFinset _ (· ≤ ·)⟩
    · exact fun l hl ↦ congrArg (fun l ↦ f (l.map x)) (hWords l (List.mem_toFinset.mp hl)).2.symm
  have hMap (l : List (Fin n)) (j : ℕ) :
      (l.map x).sublistsLen j = (l.sublistsLen j).map (List.map x) := by
    induction l generalizing j with
    | nil => cases j <;> simp
    | cons a l ih => cases j <;> simp [ih,List.map_map,Function.comp_def]
  have hFn : List.ofFn x = (List.finRange n).map x := by
    rw [List.finRange,List.map_ofFn]
    rfl
  calc
    _ = ∑ s ∈ S, ∑ e ∈ Finset.univ.filter (fun e : Fin k ↪ Fin n ↦ embeddingSupport e = s),
          f (List.ofFn (x ∘ e)) :=
      (Finset.sum_fiberwise_of_maps_to (fun e _ ↦ hSupp e) _).symm
    _ = (k.factorial:ℝ) * (∑ s ∈ S, g s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hFiber
    _ = _ := by rw [hEnumerate,hFn,hMap,List.map_map]; rfl

end NHBandPoisson
