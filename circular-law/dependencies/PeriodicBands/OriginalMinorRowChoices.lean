module

public import PeriodicBands.OriginalRectangularRowTensors
public import PeriodicBands.CoordinateExteriorFrame

/-! # Distinct ordered minors and determinant permutations use distinct actual independent row-label monomials -/

@[expose] public section
noncomputable section
open Matrix Set.powersetCard
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

def originalMinorRowChoice {m d : ℕ} (I : Set.powersetCard (Fin d) m) (σ : Equiv.Perm (Fin m)) :
    Fin m → Option (Fin d) := fun t => some (ofFinEmbEquiv.symm I (σ t))

theorem original_minor_row_choice_injective {m d : ℕ} :
    Function.Injective (fun p : Set.powersetCard (Fin d) m × Equiv.Perm (Fin m) => originalMinorRowChoice p.1 p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  have hRow (t : Fin m) : ofFinEmbEquiv.symm I (σ t) = ofFinEmbEquiv.symm J (τ t) :=
    Option.some.inj (congrFun h t)
  have hRange (x : Fin d) : x ∈ Set.range (ofFinEmbEquiv.symm I) ↔ x ∈ Set.range (ofFinEmbEquiv.symm J) := by
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨τ (σ.symm j), ?_⟩
      simpa only [Equiv.apply_symm_apply] using (hRow (σ.symm j)).symm
    · rintro ⟨j, rfl⟩
      refine ⟨σ (τ.symm j), ?_⟩
      simpa only [Equiv.apply_symm_apply] using hRow (τ.symm j)
  have hIJ : I = J := by
    apply Subtype.ext
    apply Finset.ext
    intro x
    change x ∈ I ↔ x ∈ J
    rw [← mem_range_ofFinEmbEquiv_symm_iff_mem, ← mem_range_ofFinEmbEquiv_symm_iff_mem]
    exact hRange x
  subst J
  have hστ : σ = τ := by
    apply Equiv.ext
    intro t
    exact (ofFinEmbEquiv.symm I).injective (hRow t)
  exact Prod.ext rfl hστ

theorem original_minor_row_choice_eq_iff {m d : ℕ} (I J : Set.powersetCard (Fin d) m)
    (σ τ : Equiv.Perm (Fin m)) : originalMinorRowChoice I σ = originalMinorRowChoice J τ ↔ I = J ∧ σ = τ := by
  constructor
  · intro h
    have hPair := original_minor_row_choice_injective (a₁ := (I, σ)) (a₂ := (J, τ)) h
    exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end PeriodicBands
