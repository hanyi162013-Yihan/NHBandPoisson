module

public import NHBandPoisson.ConditionalRowMoment
public import NHBandPoisson.OpenBox

/-! Split the supported Gaussian entries into one row and its exterior. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev BoxEntrySupport (W ℓ : ℕ) := Site W ℓ × Site W ℓ → Prop

abbrev SupportedBoxEntry (P : BoxEntrySupport W ℓ) := {p // P p}

abbrev BoxRowColumns (P : BoxEntrySupport W ℓ) (i : Site W ℓ) := {j : Site W ℓ // P (i,j)}

abbrev BoxRowExterior (P : BoxEntrySupport W ℓ) (i : Site W ℓ) :=
  {p : SupportedBoxEntry P // p.val.1 ≠ i}

def activeRowEntryEquiv (P : BoxEntrySupport W ℓ) (i : Site W ℓ) :
    BoxRowColumns P i ≃ {p : SupportedBoxEntry P // ¬ p.val.1 ≠ i} where
  toFun j := ⟨⟨(i,j.val), j.property⟩, not_not.mpr rfl⟩
  invFun p := ⟨p.val.val.2, by
    have h : p.val.val.1 = i := not_not.mp p.property
    exact Eq.mp (congrArg (fun j ↦ P (j,p.val.val.2)) h) p.val.property⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext (not_not.mp p.property).symm rfl))

/-- The sample space of entries split into the exterior and the chosen row. -/
noncomputable def splitBoxRow (P : BoxEntrySupport W ℓ) (i : Site W ℓ) :
    (SupportedBoxEntry P → ℂ) ≃ᵐ (BoxRowExterior P i → ℂ) × (BoxRowColumns P i → ℂ) :=
  let p := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : SupportedBoxEntry P ↦ ℂ)
    (fun j ↦ j.val.1 ≠ i)
  let e := MeasurableEquiv.piCongrLeft (fun _ : BoxRowColumns P i ↦ ℂ) (activeRowEntryEquiv P i).symm
  p.trans ((MeasurableEquiv.refl _).prodCongr e)

theorem map_splitBoxRow_of_measure (ν : Measure ℂ) [IsProbabilityMeasure ν] (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ) :
    (Measure.pi (fun _ : SupportedBoxEntry P ↦ ν)).map (splitBoxRow P i) =
      (Measure.pi (fun _ : BoxRowExterior P i ↦ ν)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ ν)) := by
  let p := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : SupportedBoxEntry P ↦ ℂ)
    (fun j ↦ j.val.1 ≠ i)
  let e := MeasurableEquiv.piCongrLeft (fun _ : BoxRowColumns P i ↦ ℂ) (activeRowEntryEquiv P i).symm
  have he := (measurePreserving_piCongrLeft (fun _ : BoxRowColumns P i ↦ ν)
    (activeRowEntryEquiv P i).symm).map_eq
  have hp := (measurePreserving_piEquivPiSubtypeProd (fun _ : SupportedBoxEntry P ↦ ν)
    (fun j ↦ j.val.1 ≠ i)).map_eq
  change (Measure.pi (fun _ : SupportedBoxEntry P ↦ ν)).map (Prod.map id e ∘ p) = _
  rw [← Measure.map_map (measurable_id.prodMap e.measurable) p.measurable, hp,
    ← Measure.map_prod_map _ _ measurable_id e.measurable, Measure.map_id, he]

theorem map_splitBoxRow (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ) :
    (Measure.pi (fun _ : SupportedBoxEntry P ↦ entryLaw W)).map (splitBoxRow P i) =
      (Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)) :=
  map_splitBoxRow_of_measure (entryLaw W) P i

/-- Place the exterior samples in the box with the selected row set to zero. -/
def assembleBoxRowExterior (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ)
    (x : BoxRowExterior P i → ℂ) : BandMatrix W ℓ :=
  fun j k ↦ if h : P (j,k) then if hj : j ≠ i then x ⟨⟨(j,k),h⟩,hj⟩ else 0 else 0

theorem continuous_assembleBoxRowExterior (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ) :
    Continuous (assembleBoxRowExterior P i) := by
  refine continuous_matrix fun j k ↦ ?_
  by_cases h : P (j,k)
  · by_cases hj : j ≠ i
    · simpa [assembleBoxRowExterior, h, hj] using
        continuous_apply (⟨⟨(j,k),h⟩,hj⟩ : BoxRowExterior P i)
    · simpa [assembleBoxRowExterior, h, hj] using (continuous_const (y := (0 : ℂ)))
  · simpa [assembleBoxRowExterior, h] using (continuous_const (y := (0 : ℂ)))

/-- Reassemble the matrix from the exterior and the row. -/
noncomputable def assembleSplitBoxRow (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ)
    (x : (BoxRowExterior P i → ℂ) × (BoxRowColumns P i → ℂ)) : BandMatrix W ℓ :=
  addGaussianRow (assembleBoxRowExterior P i x.1) i (Function.Embedding.subtype (fun j ↦ P (i,j))) x.2

theorem continuous_assembleSplitBoxRow (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ) :
    Continuous (assembleSplitBoxRow P i) := by
  unfold assembleSplitBoxRow addGaussianRow
  apply ((continuous_assembleBoxRowExterior P i).comp continuous_fst).add
  apply continuous_finsetSum
  intro q _
  apply continuous_matrix
  intro j k
  by_cases h : i = j ∧ q.val = k
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Function.Embedding.subtype_apply, Matrix.single_apply_same]
    exact (continuous_apply q).comp continuous_snd
  · simp only [Function.Embedding.subtype_apply, Matrix.single_apply_of_ne _ _ _ _ _ h]
    exact continuous_const

theorem assembleSplitBoxRow_splitBoxRow (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (x : SupportedBoxEntry P → ℂ) (j k : Site W ℓ) :
    assembleSplitBoxRow P i (splitBoxRow P i x) j k = if h : P (j,k) then x ⟨(j,k),h⟩ else 0 := by
  classical
  by_cases hj : j = i
  · subst j
    unfold assembleSplitBoxRow addGaussianRow
    simp only [Matrix.add_apply, Matrix.sum_apply]
    have hp : assembleBoxRowExterior P i (splitBoxRow P i x).1 i k = 0 := by simp [assembleBoxRowExterior]
    rw [hp, zero_add]
    by_cases h : P (i,k)
    · rw [dite_eq_left h]
      let q : BoxRowColumns P i := ⟨k,h⟩
      rw [Finset.sum_eq_single q]
      · rw [show (Function.Embedding.subtype (fun j ↦ P (i,j))) q = k from rfl, Matrix.single_apply_same]
        let e := activeRowEntryEquiv P i
        let y (p : {p : SupportedBoxEntry P // ¬ p.val.1 ≠ i}) := x p.val
        change MeasurableEquiv.piCongrLeft (fun _ : BoxRowColumns P i ↦ ℂ) e.symm y q =
          x ⟨(i,k),h⟩
        calc
          _ = y (e q) := by
            simpa only [Equiv.symm_apply_apply] using
              MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : BoxRowColumns P i ↦ ℂ) e.symm y (e q)
          _ = _ := by
            dsimp [y, e, activeRowEntryEquiv, q]
      · intro a _ ha
        apply Matrix.single_apply_of_col_ne
        exact fun he ↦ ha (Subtype.ext he)
      · exact fun hq ↦ (hq (Finset.mem_univ _)).elim
    · rw [dite_eq_right h]
      apply Finset.sum_eq_zero
      intro a _
      apply Matrix.single_apply_of_col_ne
      exact fun he ↦ h (he ▸ a.property)
  · unfold assembleSplitBoxRow
    rw [addGaussianRow_off_pin _ _ _ _ hj]
    by_cases h : P (j,k)
    · rw [dite_eq_left h, assembleBoxRowExterior, dite_eq_left h, dite_eq_left hj]
      rfl
    · simp [assembleBoxRowExterior, h]

/-- A Gaussian ring is sampled by taking the chosen row independently
of all exterior samples. -/
theorem matrixLaw_eq_map_splitBoxRow (W ℓ : ℕ) (i : Site W ℓ) :
    matrixLaw W ℓ =
      ((Measure.pi (fun _ : BoxRowExterior (fun p ↦ Adjacent p.1.1 p.2.1) i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns (fun p ↦ Adjacent p.1.1 p.2.1) i ↦ entryLaw W))).map
          (assembleSplitBoxRow (fun p ↦ Adjacent p.1.1 p.2.1) i) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1
  let : DecidablePred P := fun p ↦ inferInstanceAs (Decidable (Adjacent p.1.1 p.2.1))
  have he : assembleSplitBoxRow P i ∘ splitBoxRow P i = (assemble (W := W) (ℓ := ℓ)) := by
    funext x j k
    exact assembleSplitBoxRow_splitBoxRow P i x j k
  unfold matrixLaw sampleLaw
  rw [← he, ← Measure.map_map (continuous_assembleSplitBoxRow P i).measurable
    (splitBoxRow P i).measurable, map_splitBoxRow P i]

/-- The same independence holds for a row of an ordinary open chain. -/
theorem openMatrixLaw_eq_map_splitBoxRow (W ℓ : ℕ) (i : Site W ℓ) :
    openMatrixLaw W ℓ =
      ((Measure.pi (fun _ : BoxRowExterior (fun p ↦ OpenAdjacent p.1.1 p.2.1) i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns (fun p ↦ OpenAdjacent p.1.1 p.2.1) i ↦ entryLaw W))).map
          (assembleSplitBoxRow (fun p ↦ OpenAdjacent p.1.1 p.2.1) i) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let : DecidablePred P := fun p ↦ inferInstanceAs (Decidable (OpenAdjacent p.1.1 p.2.1))
  have he : assembleSplitBoxRow P i ∘ splitBoxRow P i = (assembleOpen (W := W) (ℓ := ℓ)) := by
    funext x j k
    exact assembleSplitBoxRow_splitBoxRow P i x j k
  unfold openMatrixLaw openSampleLaw
  rw [← he, ← Measure.map_map (continuous_assembleSplitBoxRow P i).measurable
    (splitBoxRow P i).measurable, map_splitBoxRow P i]

end NHBandPoisson
