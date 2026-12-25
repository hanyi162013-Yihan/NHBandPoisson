module

public import NHBandPoisson.RevisedOpenZeroFlux

/-! Pay for a bad exterior vertex by including it in the rounded
region. It removes one boundary charge W and adds at most one such
charge. This extends the interval estimate to all sets without first
bounding the length of a run of bad vertices. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedRing
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} [Fintype I] [DecidableEq I] {W n : ℕ}
    {P : I → I → Prop} [DecidableRel P] {D S : Finset I}
    {C ε : ℝ} {e : I → ℝ} {u v : I}

def neighbors (P : I → I → Prop) [DecidableRel P] (i : I) :=
  univ.filter fun j ↦ j≠i ∧ P i j

structure Chain (P : I → I → Prop) [DecidableRel P] (D : Finset I) : Prop where
  symm : ∀ {i j},P i j → P j i
  degree : ∀ i,(neighbors P i).card+(if i∈D then 1 else 0)≤2
  ends : D.card≤2

theorem Chain.degree_le (h : Chain P D) (i : I) : (neighbors P i).card≤2 :=
  (Nat.le_add_right _ _).trans (h.degree i)

theorem ring_chain [NeZero n] : Chain Adjacent (∅ : Finset (Fin n)) := by
  refine ⟨adjacent_symm,?_,by simp⟩
  intro i
  have hs : neighbors Adjacent i ⊆ {i-1,i+1} := by
    intro j hj
    obtain ⟨_,hne,h⟩ := mem_filter.mp hj
    rcases (adjacent_iff_add_one _ _).mp h with rfl|h|h
    · contradiction
    · simp [← h]
    · exact mem_insert.mpr (.inl (eq_sub_iff_add_eq.mpr h))
  simpa using (card_le_card hs).trans (card_le_two)

theorem open_chain (hn : 3≤n+1) : Chain OpenAdjacent (pathEnds n) := by
  refine ⟨(bandShape_open hn).symm,?_,card_le_two⟩
  intro i
  by_cases hi : i∈pathEnds n
  · rw [ite_eq_left hi]
    have h₁ : (neighbors OpenAdjacent i).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨_,ha,h⟩ := mem_filter.mp ha
      obtain ⟨_,hb,h'⟩ := mem_filter.mp hb
      simp only [pathEnds,mem_insert,mem_singleton,OpenAdjacent,Fin.ext_iff,Fin.val_zero,
        Fin.val_last] at hi h h' ha hb ⊢
      omega
    omega
  · rw [ite_eq_right hi,add_zero]
    exact (card_le_card (show neighbors OpenAdjacent i⊆neighbors Adjacent i from
      fun _ hj ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.1,
        openAdjacent_adjacent (mem_filter.mp hj).2.2⟩)).trans
        (ring_chain.degree_le i)

def capped (W : ℕ) (ε : ℝ) (e : I → ℝ) (i : I) := if e i≤ε*W then e i else (W:ℝ)

omit [Fintype I] [DecidableEq I] in
theorem capped_unit (he : ∀ i,0≤e i) (hε : ε≤1) (i : I) :
    0≤capped W ε e i ∧ capped W ε e i≤W := by
  unfold capped
  split
  · next h => exact ⟨he i,h.trans (mul_le_of_le_one_left (by positivity) hε)⟩
  · exact ⟨by positivity,le_rfl⟩

theorem boundary_after (hu : (u,v)∈edgeBoundary P S) :
    edgeBoundary P (insert v S) ⊆
      (edgeBoundary P S).erase (u,v) ∪ {v} ×ˢ ((neighbors P v).erase u) := by
  have h₀ := (mem_edgeBoundary.mp hu).1
  rintro ⟨i,j⟩ hji
  obtain ⟨hi,hj,hij⟩ := mem_edgeBoundary.mp hji
  simp only [mem_insert,not_or] at hi hj
  rcases hi with rfl|hi
  · refine mem_union.mpr (.inr (mem_product.mpr ⟨mem_singleton_self _,
      mem_erase.mpr ⟨fun he ↦ hj.2 ((show j=u from he).symm ▸ h₀), mem_filter.mpr ⟨mem_univ _,hj.1,hij⟩⟩⟩))
  · exact mem_union.mpr (.inl (mem_erase.mpr ⟨fun he ↦ hj.1 (congrArg Prod.snd he),
      mem_edgeBoundary.mpr ⟨hi,hj.2,hij⟩⟩))

theorem boundary_insert (h : Chain P D) (he : ∀ i,0≤e i) (he' : ∀ i,e i≤W)
    (hu : (u,v)∈edgeBoundary P S) (hv : e v=W) :
    boundaryCost P W D (insert v S) e≤boundaryCost P W D S e := by
  have h₀ := mem_edgeBoundary.mp hu
  have hvu : u∈neighbors P v := mem_filter.mpr ⟨mem_univ _,
    fun he ↦ h₀.2.1 (he ▸ h₀.1),h.symm h₀.2.2⟩
  let F := (edgeBoundary P S).erase (u,v)
  let G := {v} ×ˢ ((neighbors P v).erase u)
  have h₁ : (∑ p∈edgeBoundary P (insert v S),e p.2) ≤ (∑ p∈F,e p.2)+(G.card:ℝ)*W := by
    refine (sum_le_sum_of_subset_of_nonneg (boundary_after hu) (fun _ _ _ ↦ he _)).trans ?_
    have hint := sum_union_inter (s₁:=F) (s₂:=G) (f:=fun t : I × I ↦ e t.2)
    have hu' := (le_add_of_nonneg_right (sum_nonneg (s:=F∩G) (f:=fun t ↦ e t.2) (fun _ _ ↦ he _))).trans_eq hint
    refine hu'.trans (add_le_add le_rfl ?_)
    exact (sum_le_sum (s:=G) fun t _ ↦ he' t.2).trans_eq (by simp)
  have h₂ : (∑ p∈F,e p.2)+(W:ℝ)=∑ p∈edgeBoundary P S,e p.2 := by
    simpa [F,hv] using sum_erase_add _ (fun p : I × I ↦ e p.2) hu
  have h₃ : G.card+(insert v S ∩ D).card ≤ 1+(S∩D).card := by
    have hd := h.degree v
    unfold G
    rw [card_product,card_singleton,one_mul,card_erase_of_mem hvu]
    by_cases hi : v∈D
    · rw [ite_eq_left hi] at hd
      have hi' : insert v S ∩ D=insert v (S ∩ D) := by ext t; by_cases ht : t=v <;> simp [ht,hi]
      rw [hi',card_insert_of_notMem (fun h' ↦ h₀.2.1 (mem_inter.mp h').1)]
      omega
    · rw [ite_eq_right hi] at hd
      have hi' : insert v S ∩ D=S ∩ D := by ext t; by_cases ht : t=v <;> simp [ht,hi]
      rw [hi']
      omega
  have h₄ : (G.card:ℝ)+(↑(insert v S ∩ D).card:ℝ)≤1+(↑(S∩D).card:ℝ) := by exact_mod_cast h₃
  unfold boundaryCost
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) W)]

end NHBandPoisson.RevisedOpen
