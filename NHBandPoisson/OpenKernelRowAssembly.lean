module

public import NHBandPoisson.OpenKernelRetainedRows

/-! The full Gaussian sample split into retained rows and the omitted row. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

variable {W ℓ : ℕ}

def openKernelAllRowsIndexEquiv (i : Site W ℓ) :
    ((Σ r : DeletedSite i, OpenKernelActive r.val) ⊕ OpenKernelActive i) ≃ OpenDirectedEntry W ℓ where
  toFun
    | Sum.inl ⟨r,j⟩ => ⟨(r.val,j.val),j.property⟩
    | Sum.inr j => ⟨(i,j.val),j.property⟩
  invFun p := if h : p.val.1 = i then
      Sum.inr ⟨p.val.2, by simpa only [h] using p.property⟩
    else Sum.inl ⟨⟨p.val.1,h⟩,⟨p.val.2,p.property⟩⟩
  left_inv p := by
    rcases p with ⟨r,j⟩ | j
    · simp only [dite_eq_right r.property]
    · simp
  right_inv p := by
    by_cases hp : p.val.1 = i
    · simp only [dite_eq_left hp]
      exact Subtype.ext (Prod.ext hp.symm rfl)
    · simp only [dite_eq_right hp]

/-- Separating all sampled entries by their retained or omitted row
is a coordinate reindexing. -/
noncomputable def splitOpenKernelAllRows (i : Site W ℓ) :
    (OpenDirectedEntry W ℓ → ℂ) ≃ᵐ OpenKernelRetainedRows i × (OpenKernelActive i → ℂ) :=
  let I := (Σ r : DeletedSite i, OpenKernelActive r.val) ⊕ OpenKernelActive i
  let e := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) (openKernelAllRowsIndexEquiv i).symm
  let t := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ↦ ℂ)
  let c := MeasurableEquiv.piCurry (fun (r : DeletedSite i) (_ : OpenKernelActive r.val) ↦ ℂ)
  e.trans (t.trans (c.prodCongr (MeasurableEquiv.refl _)))

theorem measurePreserving_splitOpenKernelAllRows (i : Site W ℓ) :
    MeasurePreserving (splitOpenKernelAllRows i) (openSampleLaw W ℓ)
      ((Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelActive r.val ↦ entryLaw W))).prod
        (Measure.pi (fun _ : OpenKernelActive i ↦ entryLaw W))) := by
  let S := Σ r : DeletedSite i, OpenKernelActive r.val
  let T := OpenKernelActive i
  let I := S ⊕ T
  have he := measurePreserving_piCongrLeft (fun _ : I ↦ entryLaw W) (openKernelAllRowsIndexEquiv i).symm
  have ht := measurePreserving_sumPiEquivProdPi (fun _ : I ↦ entryLaw W)
  have hc := measurePreserving_piCurry (fun (r : DeletedSite i) (_ : OpenKernelActive r.val) ↦ entryLaw W)
  have hid := MeasurePreserving.id (Measure.pi (fun _ : T ↦ entryLaw W))
  exact (hc.prod hid).comp (ht.comp he)

theorem assembleOpenKernelRows_splitAllRows (i : Site W ℓ) (x : OpenDirectedEntry W ℓ → ℂ) :
    assembleOpenKernelRows i (splitOpenKernelAllRows i x).1 (splitOpenKernelAllRows i x).2 =
      assembleOpen x := by
  funext r j
  unfold assembleOpenKernelRows assembleOpen
  by_cases h : OpenAdjacent r.1 j.1
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases hr : r=i
    · subst r
      rw [dite_eq_left rfl]
      exact piCongrLeft_complex_apply (openKernelAllRowsIndexEquiv i) x
        (Sum.inr (⟨j,h⟩ : OpenKernelActive i))
    · rw [dite_eq_right hr]
      exact piCongrLeft_complex_apply (openKernelAllRowsIndexEquiv i) x
        (Sum.inl ⟨⟨r,hr⟩,⟨j,h⟩⟩)
  · rw [dite_eq_right h, dite_eq_right h]

theorem openMatrixLaw_eq_map_assembleOpenKernelRows (i : Site W ℓ) :
    openMatrixLaw W ℓ =
      ((Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelActive r.val ↦ entryLaw W))).prod
        (Measure.pi (fun _ : OpenKernelActive i ↦ entryLaw W))).map
          (fun p ↦ assembleOpenKernelRows i p.1 p.2) := by
  rw [← (measurePreserving_splitOpenKernelAllRows i).map_eq,
    Measure.map_map (continuous_assembleOpenKernelRows i).measurable (splitOpenKernelAllRows i).measurable,
    show (fun p ↦ assembleOpenKernelRows i p.1 p.2) ∘ splitOpenKernelAllRows i = assembleOpen
      from funext (assembleOpenKernelRows_splitAllRows i)]
  rfl

end NHBandPoisson
