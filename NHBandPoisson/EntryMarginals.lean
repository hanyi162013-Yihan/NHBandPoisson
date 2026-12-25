module

public import NHBandPoisson.IndependentEntryGroups

/-! A subfamily of independent entries keeps its original product law. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

theorem measurePreserving_pi_restrict_embedding {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (e : J ↪ I) (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : I → X ↦ fun j : J ↦ x (e j))
      (Measure.pi (fun _ : I ↦ μ)) (Measure.pi (fun _ : J ↦ μ)) := by
  classical
  let P (i : I) := i∈Set.range e
  let R := {i : I // P i}
  let : Fintype R := Subtype.fintype P
  let t : J ≃ R := Equiv.ofInjective e e.injective
  let L := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ X) P
  let E := MeasurableEquiv.piCongrLeft (fun _ : J ↦ X) t.symm
  have hL := measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ μ) P
  have hE := measurePreserving_piCongrLeft (fun _ : J ↦ μ) t.symm
  have hF : MeasurePreserving (Prod.fst : (R → X) × ({i : I // ¬ P i} → X) → (R → X))
      ((Measure.pi (fun _ : R ↦ μ)).prod (Measure.pi (fun _ : {i : I // ¬P i} ↦ μ)))
      (Measure.pi (fun _ : R ↦ μ)) := measurePreserving_fst
  have h := hE.comp (hF.comp hL)
  have hEq : (E ∘ Prod.fst ∘ L) = (fun x : I → X ↦ fun j : J ↦ x (e j)) := by
    funext x j
    have hj : (Prod.fst (L x)) (t j)= x (e j) := rfl
    have h₀ := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ X) t.symm
      (Prod.fst (L x)) (t j)
    rw [Equiv.symm_apply_apply] at h₀
    exact h₀.trans hj
  change MeasurePreserving (E ∘ (Prod.fst ∘ L)) _ _ at h
  exact hEq ▸ h

/-- Disjoint coordinate families have the product of their marginal laws. -/
theorem measurePreserving_pi_disjoint_groups {I G X : Type*} {S : G → Type*}
    [Fintype I] [Fintype G] [∀ g, Fintype (S g)] [MeasurableSpace X]
    (E : ∀ g, S g ↪ I)
    (hDisjoint : ∀ g h, g≠h → Disjoint (Set.range (E g)) (Set.range (E h)))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : I → X ↦ fun g j ↦ x (E g j))
      (Measure.pi (fun _ : I ↦ μ)) (Measure.pi (fun g : G ↦ Measure.pi (fun _ : S g ↦ μ))) := by
  let F (t : Σ g, S g) := E t.1 t.2
  have hF : Function.Injective F := by
    rintro ⟨g,a⟩ ⟨h,b⟩ he
    by_cases hEq : g=h
    · subst h
      exact congrArg (Sigma.mk g) ((E g).injective he)
    · exact ((Set.disjoint_left.mp (hDisjoint g h hEq)) ⟨a,rfl⟩ ⟨b,he.symm⟩).elim
  let e : (Σ g, S g) ↪ I := ⟨F,hF⟩
  exact (measurePreserving_entryGroups (Equiv.refl (Σ g, S g)) μ).comp
    (measurePreserving_pi_restrict_embedding e μ)

end NHBandPoisson
