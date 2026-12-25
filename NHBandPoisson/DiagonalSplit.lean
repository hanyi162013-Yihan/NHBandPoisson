module

public import NHBandPoisson.Model
public import Mathlib.Topology.Instances.Matrix

/-! Independence of the diagonal and the rest of the periodic ensemble. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

def IsDiagonalEntry (p : DirectedEntry W ℓ) : Prop := p.val.1 = p.val.2

instance (p : DirectedEntry W ℓ) : Decidable (IsDiagonalEntry p) := by
  unfold IsDiagonalEntry
  infer_instance

abbrev OffDiagonalEntry (W ℓ : ℕ) :=
  {p : DirectedEntry W ℓ // ¬ IsDiagonalEntry p}

def diagonalEntryEquiv (W ℓ : ℕ) : Site W ℓ ≃ {p : DirectedEntry W ℓ // IsDiagonalEntry p} where
  toFun i := ⟨⟨(i, i), Or.inl rfl⟩, rfl⟩
  invFun p := p.val.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl p.property))

/-- Place the off-diagonal samples on their supported sites and set the diagonal to zero. -/
def assembleOffDiagonal (x : OffDiagonalEntry W ℓ → ℂ) : BandMatrix W ℓ :=
  fun i j ↦ if h : Adjacent i.1 j.1 then
    if hne : i ≠ j then x ⟨⟨(i, j), h⟩, hne⟩ else 0
  else 0

theorem continuous_assembleOffDiagonal (W ℓ : ℕ) :
    Continuous (assembleOffDiagonal (W := W) (ℓ := ℓ)) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases h : Adjacent i.1 j.1
  · by_cases hij : i ≠ j
    · simpa only [assembleOffDiagonal, dite_eq_left h, dite_eq_left hij] using
        (continuous_apply (⟨⟨(i, j), h⟩, hij⟩ : OffDiagonalEntry W ℓ))
    · simpa only [assembleOffDiagonal, dite_eq_left h, dite_eq_right hij] using
        (continuous_const : Continuous (fun _ : OffDiagonalEntry W ℓ → ℂ ↦ (0 : ℂ)))
  · simpa only [assembleOffDiagonal, dite_eq_right h] using
      (continuous_const : Continuous (fun _ : OffDiagonalEntry W ℓ → ℂ ↦ (0 : ℂ)))

noncomputable def diagonalLaw (W ℓ : ℕ) : Measure (BandVector W ℓ) :=
  Measure.pi (fun _ ↦ entryLaw W)

noncomputable def offDiagonalLaw (W ℓ : ℕ) : Measure (OffDiagonalEntry W ℓ → ℂ) :=
  Measure.pi (fun _ ↦ entryLaw W)

instance (W ℓ : ℕ) : IsProbabilityMeasure (diagonalLaw W ℓ) := by
  unfold diagonalLaw
  infer_instance

instance (W ℓ : ℕ) : IsProbabilityMeasure (offDiagonalLaw W ℓ) := by
  unfold offDiagonalLaw
  infer_instance

def splitAssemble (p : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ)) : BandMatrix W ℓ :=
  assembleOffDiagonal p.2 + Matrix.diagonal p.1

theorem continuous_splitAssemble (W ℓ : ℕ) : Continuous (splitAssemble (W := W) (ℓ := ℓ)) :=
  ((continuous_assembleOffDiagonal W ℓ).comp continuous_snd).add
    (continuous_fst.matrix_diagonal)

private noncomputable def splitSamples (W ℓ : ℕ) : (DirectedEntry W ℓ → ℂ) ≃ᵐ
    (BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ)) :=
  let partition := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : DirectedEntry W ℓ ↦ ℂ)
    IsDiagonalEntry
  let rename := MeasurableEquiv.piCongrLeft (fun _ : Site W ℓ ↦ ℂ) (diagonalEntryEquiv W ℓ).symm
  partition.trans (rename.prodCongr (MeasurableEquiv.refl _))

private theorem splitSamples_map (W ℓ : ℕ) :
    (sampleLaw W ℓ).map (splitSamples W ℓ) = (diagonalLaw W ℓ).prod (offDiagonalLaw W ℓ) := by
  let partition := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : DirectedEntry W ℓ ↦ ℂ)
    IsDiagonalEntry
  let rename := MeasurableEquiv.piCongrLeft (fun _ : Site W ℓ ↦ ℂ) (diagonalEntryEquiv W ℓ).symm
  have hr := (measurePreserving_piCongrLeft (fun _ : Site W ℓ ↦ entryLaw W)
    (diagonalEntryEquiv W ℓ).symm).map_eq
  have hp := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : DirectedEntry W ℓ ↦ entryLaw W) IsDiagonalEntry).map_eq
  change (sampleLaw W ℓ).map (Prod.map rename id ∘ partition) = _
  rw [← Measure.map_map (rename.measurable.prodMap measurable_id) partition.measurable]
  change (((Measure.pi fun _ : DirectedEntry W ℓ ↦ entryLaw W).map partition).map
    (Prod.map rename id)) = _
  rw [hp, ← Measure.map_prod_map _ _ rename.measurable measurable_id, hr, Measure.map_id]
  rfl

/-- Reassembling independent diagonal and off-diagonal samples gives the original law. -/
theorem matrixLaw_eq_map_split (W ℓ : ℕ) :
    matrixLaw W ℓ = ((diagonalLaw W ℓ).prod (offDiagonalLaw W ℓ)).map splitAssemble := by
  have heq : splitAssemble ∘ splitSamples W ℓ = assemble (W := W) (ℓ := ℓ) := by
    funext x i j
    by_cases h : i = j
    · subst j
      simp only [Function.comp_apply, splitAssemble, Matrix.add_apply, Matrix.diagonal_apply_eq,
        assembleOffDiagonal, dite_eq_left (show Adjacent i.1 i.1 from Or.inl rfl),
        dite_eq_right (not_not.mpr rfl), zero_add, assemble]
      rfl
    · by_cases hs : Adjacent i.1 j.1
      · simp only [Function.comp_apply, splitAssemble, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
          assembleOffDiagonal, dite_eq_left hs, dite_eq_left h, add_zero, assemble]
        rfl
      · simp only [Function.comp_apply, splitAssemble, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
          assembleOffDiagonal, dite_eq_right hs, zero_add, assemble]
  rw [matrixLaw, ← splitSamples_map, Measure.map_map (continuous_splitAssemble W ℓ).measurable
    (splitSamples W ℓ).measurable, heq]

end NHBandPoisson
