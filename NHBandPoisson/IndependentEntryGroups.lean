module

public import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact regrouping of independent entry coordinates into disjoint
families, such as gaps, joining bonds, and kept diagonal blocks. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I G X : Type*} {S : G → Type*} [MeasurableSpace X]

def entryGroupsMeasurableEquiv [Fintype I] [Fintype G] [∀ g, Fintype (S g)]
    (e : I ≃ Σ g, S g) : (I → X) ≃ᵐ ((g : G) → S g → X) where
  toFun x g j := x (e.symm ⟨g,j⟩)
  invFun y i := y (e i).1 (e i).2
  left_inv x := funext fun i ↦ congrArg x (e.symm_apply_apply i)
  right_inv y := funext fun g ↦ funext fun j ↦ congrArg (fun t : Σ g, S g ↦ y t.1 t.2) (e.apply_symm_apply ⟨g,j⟩)
  measurable_toFun := measurable_pi_iff.mpr fun g ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e.symm ⟨g,j⟩)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1)

/-- The law of the regrouped entries is the product of the laws of the
groups, even when the groups have different finite sizes. -/
theorem measurePreserving_entryGroups [Fintype I] [Fintype G] [∀ g, Fintype (S g)]
    (e : I ≃ Σ g, S g) (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (entryGroupsMeasurableEquiv e) (Measure.pi (fun _ : I ↦ μ))
      (Measure.pi (fun g : G ↦ Measure.pi (fun _ : S g ↦ μ))) := by
  let E := entryGroupsMeasurableEquiv (X := X) e
  let ν := Measure.pi (fun g : G ↦ Measure.pi (fun _ : S g ↦ μ))
  have hm : ν.map E.symm=Measure.pi (fun _ : I ↦ μ) := by
    symm
    apply Measure.pi_eq
    intro U hU
    have hRect : E.symm ⁻¹' Set.univ.pi U =
        Set.univ.pi (fun g : G ↦ Set.univ.pi (fun j : S g ↦ U (e.symm ⟨g,j⟩))) := by
      ext y
      simp only [Set.mem_preimage,Set.mem_univ_pi]
      let f (t : Σ g, S g) := y t.1 t.2
      change (∀ i, f (e i) ∈ U i) ↔ ∀ g j, f ⟨g,j⟩ ∈ U (e.symm ⟨g,j⟩)
      constructor
      · intro h g j
        have hh := h (e.symm ⟨g,j⟩)
        rw [e.apply_symm_apply] at hh
        exact hh
      · intro h i
        have hh : f (e i) ∈ U (e.symm (e i)) := h (e i).1 (e i).2
        rw [e.symm_apply_apply] at hh
        exact hh
    rw [Measure.map_apply E.symm.measurable (MeasurableSet.univ_pi hU),hRect]
    unfold ν
    simp only [Measure.pi_pi]
    let f (t : Σ g, S g) := μ (U (e.symm t))
    calc
      _ = ∏ t, f t := (Fintype.prod_sigma f).symm
      _ = _ := e.symm.prod_comp (fun i ↦ μ (U i))
  refine ⟨E.measurable,?_⟩
  change (Measure.pi (fun _ : I ↦ μ)).map E=ν
  rw [← hm,Measure.map_map E.measurable E.symm.measurable]
  have he : (E : _ → _) ∘ E.symm=id := funext E.apply_symm_apply
  rw [he,Measure.map_id]

end NHBandPoisson
