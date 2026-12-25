module

public import NHBandPoisson.FiniteConfigurationMatching
public import NHBandPoisson.FinitePlanarPoissonLaw

/-! The measurable event of a matching with bounded displacement
between two finite configurations. -/

@[expose] public section

open MeasureTheory Set

namespace NHBandPoisson.FinitePlanarPoisson

/-- There is a bijection of the active point labels that moves each
point by at most the given distance. -/
def MatchesWithin (r : ℝ) (p q : State) : Prop :=
  ∃ e : ↥(Finset.range p.1) ≃ ↥(Finset.range q.1), ∀ j, ‖p.2 j.val - q.2 (e j).val‖ ≤ r

private theorem matchesWithin_iff_exists_perm (r : ℝ) (p q : State) :
    MatchesWithin r p q ↔ ∃ n : ℕ, ∃ e : Equiv.Perm ↥(Finset.range n),
      p.1 = n ∧ q.1 = n ∧ ∀ j, ‖p.2 j.val - q.2 (e j).val‖ ≤ r := by
  rcases p with ⟨a,x⟩
  rcases q with ⟨b,y⟩
  change (∃ e : ↥(Finset.range a) ≃ ↥(Finset.range b), _) ↔
    ∃ n : ℕ, ∃ e : Equiv.Perm ↥(Finset.range n), a = n ∧ b = n ∧ _
  constructor
  · rintro ⟨e, he⟩
    have h : a = b := by simpa using Fintype.card_congr e
    subst b
    exact ⟨a, e, rfl, rfl, he⟩
  · rintro ⟨n, e, rfl, rfl, he⟩
    exact ⟨e, he⟩

theorem measurableSet_matchesWithin (r : ℝ) : MeasurableSet {pq : State × State | MatchesWithin r pq.1 pq.2} := by
  have he :
      {pq : State × State | MatchesWithin r pq.1 pq.2} =
        ⋃ n : ℕ, ⋃ e : Equiv.Perm ↥(Finset.range n),
          {pq : State × State | pq.1.1 = n ∧ pq.2.1 = n ∧ ∀ j,
            ‖pq.1.2 j.val - pq.2.2 (e j).val‖ ≤ r} := by
    ext pq
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,matchesWithin_iff_exists_perm]
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro e
  have hCount₁ : Measurable (fun pq : State × State ↦ pq.1.1) :=
    measurable_fst.comp measurable_fst
  have hCount₂ : Measurable (fun pq : State × State ↦ pq.2.1) :=
    measurable_fst.comp measurable_snd
  refine (hCount₁ (measurableSet_singleton n)).inter ((hCount₂ (measurableSet_singleton n)).inter ?_)
  change MeasurableSet {pq : State × State | ∀ j : ↥(Finset.range n), _}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have hFirst : Measurable (fun pq : State × State ↦ pq.1.2 j.val) :=
    (measurable_pi_apply j.val).comp (measurable_snd.comp measurable_fst)
  have hSecond : Measurable (fun pq : State × State ↦ pq.2.2 (e j).val) :=
    (measurable_pi_apply (e j).val).comp (measurable_snd.comp measurable_snd)
  exact measurableSet_le (hFirst.sub hSecond).norm measurable_const

theorem matchesWithin_of_equal_cell_counts (p q : State) {I : Type*} {B : I → Set ℂ}
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hp : ∀ j ∈ Finset.range p.1, ∃ i, p.2 j ∈ B i)
    (hq : ∀ j ∈ Finset.range q.1, ∃ i, q.2 j ∈ B i)
    (hCount : ∀ i, finitePointWindowCount (fun j : ↥(Finset.range p.1) ↦ p.2 j.val) (B i) =
      finitePointWindowCount (fun j : ↥(Finset.range q.1) ↦ q.2 j.val) (B i))
    {r : ℝ} (hDiam : ∀ i x y, x ∈ B i → y ∈ B i → ‖x-y‖ ≤ r) :
    MatchesWithin r p q := by
  let x (j : ↥(Finset.range p.1)) := p.2 j.val
  let y (j : ↥(Finset.range q.1)) := q.2 j.val
  obtain ⟨e,he⟩ := exists_equiv_of_equal_cell_counts x y hDis
    (fun j ↦ hp j.val j.property) (fun j ↦ hq j.val j.property) hCount
  exact ⟨e,fun j ↦ let ⟨i,hx,hy⟩ := he j; hDiam i _ _ hx hy⟩

end NHBandPoisson.FinitePlanarPoisson
