module

public import NHBandPoisson.RevisedRingSkew
public import NHBandPoisson.RevisedOpenUnion

/-! The only missing nearest-neighbor bond is the one joining the
physical ends. Its identically zero current fixes the current on every
bond of a path with equal row and column margins. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedRing
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ}

def pathEnds (n : ℕ) : Finset (Fin (n+1)) := {0,Fin.last n}

theorem bandShape_open (hn : 3≤n+1) : BandShape OpenAdjacent (pathEnds n) := by
  refine ⟨hn,fun _ ↦ Or.inl rfl,?_,openAdjacent_adjacent,?_⟩
  · intro i j h
    rcases h with rfl|h|h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  intro i hi j h
  simp only [pathEnds,mem_insert,mem_singleton,Fin.ext_iff,Fin.val_zero,Fin.val_last] at hi
  rcases h with rfl|h|h
  · exact Or.inl rfl
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    exact Or.inr (Or.inl h)
  · by_cases hj : j.val+1<n+1
    · rw [Nat.mod_eq_of_lt hj] at h
      exact Or.inr (Or.inr h)
    · rw [show j.val+1=n+1 by omega,Nat.mod_self] at h
      omega

theorem open_skew (hn : 3≤n+1) {x : Config W (n+1)}
    (hx : x∈carrier OpenAdjacent W) (i : Fin (n+1)) : skew x.2 i=0 := by
  have hz : Fin.last n+1=(0:Fin (n+1)) := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_last,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n+1),
      Nat.mod_self,Fin.val_zero]
  have h₁ : ¬OpenAdjacent (Fin.last n) 0 := by
    simp only [OpenAdjacent,Fin.ext_iff,Fin.val_last,Fin.val_zero]
    omega
  have h₂ : ¬OpenAdjacent 0 (Fin.last n) := by
    simp only [OpenAdjacent,Fin.ext_iff,Fin.val_last,Fin.val_zero]
    omega
  have h := (mem_carrier.mp hx).2.2
  rw [skew_constant (bandShape_open hn) hx i (Fin.last n),skew,hz,h _ _ h₁,h _ _ h₂,sub_self]

theorem open_flux (hn : 3≤n+1) {x : Config W (n+1)}
    (hx : x∈carrier OpenAdjacent W) : Flux 0 x := flux_of_skew (open_skew hn hx)

end NHBandPoisson.RevisedOpen
