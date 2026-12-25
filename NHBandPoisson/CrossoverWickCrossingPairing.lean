module

public import NHBandPoisson.CrossoverWickBlockCLT
public import NHBandPoisson.AllocationBijections

/-! The multiplicity formula for the Wick pairing counts exactly the
bijections matching the three slots across the two triples. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem card_fintype_invariant (X : Type*) (f g : Fintype X) :
    @Fintype.card X f=@Fintype.card X g :=
  congrArg (fun t : Fintype X ↦ @Fintype.card X t) (Subsingleton.elim f g)

theorem crossoverGaussianWickPairing_eq_matching_permutations (u v : Fin 3→I) :
    crossoverGaussianWickPairing u v=
      ∑ σ : Equiv.Perm (Fin 3),if ∀ i,v (σ i)=u i then (1:ℝ) else 0 := by
  classical
  have hCard (w : Fin 3→I) (i : I) :
      Fintype.card {j // w j=i}=(crossoverTripleMultiplicity w i).val :=
    Fintype.card_subtype _
  unfold crossoverGaussianWickPairing
  by_cases h : crossoverTripleMultiplicity u=crossoverTripleMultiplicity v
  · rw [ite_eq_left h,Finset.sum_boole,← Fintype.card_subtype]
    have hEq (i : I) : Fintype.card {j // u j=i}=Fintype.card {j // v j=i} := by
      rw [hCard,hCard,h]
    change (∏ i,((crossoverTripleMultiplicity u i).val.factorial:ℝ))=
      (Fintype.card (LabelPreservingEquiv u v):ℝ)
    rw [← Nat.cast_prod]
    congr 1
    symm
    calc
      _ = ∏ i, (Fintype.card {j // u j=i}).factorial := by
        convert card_labelPreservingEquiv u v hEq using 1
        apply card_fintype_invariant
      _ = _ := by simp only [hCard]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro σ _
    have hNo : ¬∀ j,v (σ j)=u j := by
      intro hσ
      apply h
      funext i
      apply Fin.ext
      rw [← hCard,← hCard]
      exact Fintype.card_congr (σ.subtypeEquiv (fun j ↦ by rw [hσ j]))
    exact ite_eq_right hNo

end NHBandPoisson
