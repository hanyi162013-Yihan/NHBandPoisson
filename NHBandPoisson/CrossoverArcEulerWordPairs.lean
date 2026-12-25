module

public import NHBandPoisson.CrossoverArcEulerWords
public import Mathlib.Data.List.Pairwise

/-! Consecutive pairs extracted from a descending mesh word have
disjoint ordered increment intervals. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem crossoverArcEulerWord_pairs_or_single {α : Type*} (w : List α) :
    (∃ p : List (α×α),w=p.flatMap (fun x ↦ [x.1,x.2])) ∨
      (∃ x : α, ∃ p : List (α×α),w=x::p.flatMap (fun x ↦ [x.1,x.2])) := by
  induction w with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons x w ih =>
    rcases ih with ⟨p,rfl⟩ | ⟨y,p,rfl⟩
    · exact Or.inr ⟨x,p,rfl⟩
    · exact Or.inl ⟨(x,y)::p,rfl⟩

theorem crossoverArcEulerWord_pairs_descending {p : List (ℕ×ℕ)}
    (hp : (p.flatMap (fun x ↦ [x.1,x.2])).Pairwise (·>·)) :
    (∀ x∈p,x.2<x.1) ∧ p.Pairwise (fun x y ↦ y.1<x.2) := by
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.pairwise_cons] at hp
    obtain ⟨hHead,hSecond,hTail⟩ := hp
    obtain ⟨hLocal,hGlobal⟩ := ih hTail
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,hGlobal⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hHead _ (by simp)
      · exact hLocal y hy
    · intro y hy
      exact hSecond _ (List.mem_flatMap.mpr ⟨y,hy,by simp⟩)

theorem crossoverArcEulerWord_pairs_indices_lt {n : ℕ} {p : List (ℕ×ℕ)}
    (hp : p.flatMap (fun x ↦ [x.1,x.2])∈crossoverArcEulerIndexWords n) :
    ∀ x∈p,x.1<n ∧ x.2<n := by
  intro x hx
  have h := (crossoverArcEulerIndexWords_descending hp).2
  exact ⟨h _ (List.mem_flatMap.mpr ⟨x,hx,by simp⟩),
    h _ (List.mem_flatMap.mpr ⟨x,hx,by simp⟩)⟩

end NHBandPoisson
