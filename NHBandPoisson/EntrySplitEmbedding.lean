module

public import NHBandPoisson.EntryMarginals

/-! Split an independent array into a chosen family and its complementary
exterior, retaining both parts of the original sample. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

variable {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]

abbrev EntryEmbeddingExterior (e : J ↪ I) := {i : I // i∉Set.range e}

noncomputable def entrySplitEmbedding (e : J ↪ I) :
    (I → X) ≃ᵐ (J → X) × (EntryEmbeddingExterior e → X) := by
  classical
  let t := Equiv.ofInjective e e.injective
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ X) (fun i ↦ i∈Set.range e)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : J ↦ X) t.symm).prodCongr (MeasurableEquiv.refl _))

omit [Fintype I] in
@[simp] theorem entrySplitEmbedding_fst_apply (e : J ↪ I) (x : I → X) (j : J) :
    (entrySplitEmbedding e x).1 j=x (e j) := by
  classical
  let t := Equiv.ofInjective e e.injective
  let L := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ X) (fun i ↦ i∈Set.range e)
  change MeasurableEquiv.piCongrLeft (fun _ : J ↦ X) t.symm (L x).1 j=x (e j)
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ X) t.symm (L x).1 (t j)
  rw [Equiv.symm_apply_apply] at h
  exact h.trans rfl

omit [Fintype I] in
@[simp] theorem entrySplitEmbedding_snd_apply (e : J ↪ I) (x : I → X) (i : EntryEmbeddingExterior e) :
    (entrySplitEmbedding e x).2 i=x i.val := rfl

omit [Fintype I] in
@[simp] theorem entrySplitEmbedding_symm_apply_inside (e : J ↪ I)
    (d : J → X) (x : EntryEmbeddingExterior e → X) (j : J) :
    (entrySplitEmbedding e).symm (d,x) (e j)=d j := by
  simpa only [MeasurableEquiv.apply_symm_apply] using
    (entrySplitEmbedding_fst_apply e ((entrySplitEmbedding e).symm (d,x)) j).symm

omit [Fintype I] in
@[simp] theorem entrySplitEmbedding_symm_apply_outside (e : J ↪ I)
    (d : J → X) (x : EntryEmbeddingExterior e → X) (i : EntryEmbeddingExterior e) :
    (entrySplitEmbedding e).symm (d,x) i.val=x i := by
  simpa only [MeasurableEquiv.apply_symm_apply] using
    (entrySplitEmbedding_snd_apply e ((entrySplitEmbedding e).symm (d,x)) i).symm

@[instance_reducible] noncomputable def entryEmbeddingExteriorFintype (e : J ↪ I) : Fintype (EntryEmbeddingExterior e) := by
  classical
  exact Subtype.fintype _

theorem measurePreserving_entrySplitEmbedding (e : J ↪ I) (μ : Measure X) [IsProbabilityMeasure μ] :
    letI := entryEmbeddingExteriorFintype e
    MeasurePreserving (entrySplitEmbedding e) (Measure.pi (fun _ : I ↦ μ))
      ((Measure.pi (fun _ : J ↦ μ)).prod (Measure.pi (fun _ : EntryEmbeddingExterior e ↦ μ))) := by
  classical
  let R := {i : I // i ∈ Set.range e}
  let : Fintype R := Subtype.fintype _
  let : Fintype (EntryEmbeddingExterior e) := Subtype.fintype _
  let t : J ≃ R := Equiv.ofInjective e e.injective
  have hL := measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ μ) (fun i ↦ i∈Set.range e)
  have hE := measurePreserving_piCongrLeft (fun _ : J ↦ μ) t.symm
  have he := hE.prod (MeasurePreserving.id (Measure.pi (fun _ : EntryEmbeddingExterior e ↦ μ)))
  exact he.comp hL

end NHBandPoisson
