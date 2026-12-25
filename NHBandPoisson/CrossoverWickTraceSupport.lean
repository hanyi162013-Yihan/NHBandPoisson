module

public import NHBandPoisson.CrossoverOrderPatternRankSum
public import Mathlib.Data.Fintype.Sum

/-! Wick contractions of the vertices of a quartic trace or of two
paired cubic traces have at most three distinct vertices. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverTraceEdge {d : ℕ} [NeZero d] {I : Type*} [DecidableEq I]
    (u : Fin d→I) (a : Fin d) : Finset I := {u a,u (a+1)}

theorem card_image_le_three_of_quartic_trace_edge_repeat {I : Type*} [DecidableEq I]
    (u : Fin 4→I) {a b : Fin 4} (hne : a≠b) (h : crossoverTraceEdge u a=crossoverTraceEdge u b) :
    (Finset.univ.image u).card≤3 := by
  by_contra! hCard
  have h₄ : (Finset.univ.image u).card=4 := by
    have hLe := Finset.card_image_le (s:=(Finset.univ : Finset (Fin 4))) (f:=u)
    rw [Finset.card_univ,Fintype.card_fin] at hLe
    omega
  have hInjective : Function.Injective u := by
    have hUniv : (Finset.univ.image u).card=(Finset.univ : Finset (Fin 4)).card := by simpa using h₄
    simpa using (Finset.card_image_iff.mp hUniv)
  have ha : u a∈crossoverTraceEdge u b := h ▸ (by simp [crossoverTraceEdge] : u a∈crossoverTraceEdge u a)
  have ha' : u (a+1)∈crossoverTraceEdge u b :=
    h ▸ (by simp [crossoverTraceEdge] : u (a+1)∈crossoverTraceEdge u a)
  simp only [crossoverTraceEdge,Finset.mem_insert,Finset.mem_singleton] at ha ha'
  have hab : a=b+1 := hInjective (ha.resolve_left fun he ↦ hne (hInjective he))
  have hNext : ∀ x y : Fin 4,x=y+1 → x+1≠y ∧ x+1≠y+1 := by decide
  exact ha'.elim (fun he ↦ (hNext a b hab).1 (hInjective he))
    (fun he ↦ (hNext a b hab).2 (hInjective he))

theorem card_image_le_three_of_paired_cubic_trace_edges {I : Type*} [DecidableEq I]
    (u : Fin 3 ⊕ Fin 3→I) (e : Equiv.Perm (Fin 3))
    (h : ∀ a,crossoverTraceEdge (u ∘ Sum.inl) a=crossoverTraceEdge (u ∘ Sum.inr) (e a)) :
    (Finset.univ.image u).card≤3 := by
  have hSubset : Finset.univ.image u⊆Finset.univ.image (u ∘ Sum.inl) := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    rcases p with a | b
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    · have hb : u (Sum.inr b)∈crossoverTraceEdge (u ∘ Sum.inr) (e (e.symm b)) := by
        rw [e.apply_symm_apply]
        simp [crossoverTraceEdge]
      have ha : u (Sum.inr b)∈crossoverTraceEdge (u ∘ Sum.inl) (e.symm b) :=
        (h (e.symm b)).symm ▸ hb
      simp only [crossoverTraceEdge,Finset.mem_insert,Finset.mem_singleton] at ha
      exact ha.elim (fun he ↦ Finset.mem_image.mpr ⟨e.symm b,Finset.mem_univ _,he.symm⟩)
        (fun he ↦ Finset.mem_image.mpr ⟨e.symm b+1,Finset.mem_univ _,he.symm⟩)
  exact (Finset.card_le_card hSubset).trans (by
    simpa using (Finset.card_image_le (s:=(Finset.univ : Finset (Fin 3))) (f:=u ∘ Sum.inl)))

theorem sum_crossoverQuarticTracePattern_binomial (F : ∀ k,(Fin 4→Fin k)→ℝ)
    (hF : ∀ {m n} (e : Fin m ↪o Fin n) (u : Fin 4→Fin m),F n (e ∘ u)=F m u)
    (hSupport : ∀ k (u : Fin 4→Fin k),
      (∀ a b : Fin 4,a≠b → crossoverTraceEdge u a≠crossoverTraceEdge u b) → F k u=0)
    (k : ℕ) :
    (∑ u : Fin 4→Fin k,F k u)=
      ∑ j∈Finset.range 4,(k.choose j:ℝ)*crossoverOrderPatternCoefficient F j := by
  refine sum_crossoverOrderPattern_binomial_of_support F hF 3 ?_ k
  intro n u hCard
  apply hSupport
  intro a b hne hEdge
  exact (not_lt_of_ge (card_image_le_three_of_quartic_trace_edge_repeat u hne hEdge)) hCard

theorem sum_crossoverCubicTracePattern_binomial (F : ∀ k,(Fin 3 ⊕ Fin 3→Fin k)→ℝ)
    (hF : ∀ {m n} (e : Fin m ↪o Fin n) (u : Fin 3 ⊕ Fin 3→Fin m),F n (e ∘ u)=F m u)
    (hSupport : ∀ k (u : Fin 3 ⊕ Fin 3→Fin k),
      (¬∃ e : Equiv.Perm (Fin 3),∀ a,
        crossoverTraceEdge (u ∘ Sum.inl) a=crossoverTraceEdge (u ∘ Sum.inr) (e a)) → F k u=0)
    (k : ℕ) :
    (∑ u : Fin 3 ⊕ Fin 3→Fin k,F k u)=
      ∑ j∈Finset.range 4,(k.choose j:ℝ)*crossoverOrderPatternCoefficient F j := by
  refine sum_crossoverOrderPattern_binomial_of_support F hF 3 ?_ k
  intro n u hCard
  apply hSupport
  rintro ⟨e,he⟩
  exact (not_lt_of_ge (card_image_le_three_of_paired_cubic_trace_edges u e he)) hCard

end NHBandPoisson
