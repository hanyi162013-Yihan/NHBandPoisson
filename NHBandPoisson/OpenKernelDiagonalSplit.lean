module

public import NHBandPoisson.OpenKernelGenericity

/-! Split the diagonals of the retained open-chain rows from the other entries. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

def IsRetainedOpenDiagonal (i : Site W ℓ) (p : OpenDirectedEntry W ℓ) : Prop :=
  p.val.1 = p.val.2 ∧ p.val.1 ≠ i

instance (i : Site W ℓ) (p : OpenDirectedEntry W ℓ) : Decidable (IsRetainedOpenDiagonal i p) := by
  unfold IsRetainedOpenDiagonal
  infer_instance

abbrev OpenKernelOtherEntry (i : Site W ℓ) :=
  {p : OpenDirectedEntry W ℓ // ¬IsRetainedOpenDiagonal i p}

def openRetainedDiagonalEquiv (i : Site W ℓ) :
    DeletedSite i ≃ {p : OpenDirectedEntry W ℓ // IsRetainedOpenDiagonal i p} where
  toFun j := ⟨⟨(j.val,j.val),Or.inl rfl⟩,⟨rfl,j.property⟩⟩
  invFun p := ⟨p.val.val.1,p.property.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl p.property.1))

/-- The retained diagonals are independent Gaussians, separately from all
other entries, including the omitted row. -/
noncomputable def splitOpenKernelDiagonal (i : Site W ℓ) :
    (OpenDirectedEntry W ℓ → ℂ) ≃ᵐ (DeletedSite i → ℂ) × (OpenKernelOtherEntry i → ℂ) :=
  let partition := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OpenDirectedEntry W ℓ ↦ ℂ)
    (IsRetainedOpenDiagonal i)
  let rename := MeasurableEquiv.piCongrLeft (fun _ : DeletedSite i ↦ ℂ) (openRetainedDiagonalEquiv i).symm
  partition.trans (rename.prodCongr (MeasurableEquiv.refl _))

theorem map_splitOpenKernelDiagonal (i : Site W ℓ) :
    (openSampleLaw W ℓ).map (splitOpenKernelDiagonal i) =
      (Measure.pi (fun _ : DeletedSite i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W)) := by
  let partition := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OpenDirectedEntry W ℓ ↦ ℂ)
    (IsRetainedOpenDiagonal i)
  let rename := MeasurableEquiv.piCongrLeft (fun _ : DeletedSite i ↦ ℂ) (openRetainedDiagonalEquiv i).symm
  have hr := (measurePreserving_piCongrLeft (fun _ : DeletedSite i ↦ entryLaw W)
    (openRetainedDiagonalEquiv i).symm).map_eq
  have hp := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : OpenDirectedEntry W ℓ ↦ entryLaw W) (IsRetainedOpenDiagonal i)).map_eq
  change (openSampleLaw W ℓ).map (Prod.map rename id ∘ partition) = _
  rw [← Measure.map_map (rename.measurable.prodMap measurable_id) partition.measurable]
  change (((Measure.pi fun _ : OpenDirectedEntry W ℓ ↦ entryLaw W).map partition).map
    (Prod.map rename id)) = _
  rw [hp, ← Measure.map_prod_map _ _ rename.measurable measurable_id, hr, Measure.map_id]

/-- Place the other entries, with all retained diagonal entries set to zero. -/
def assembleOpenKernelOther (i : Site W ℓ) (x : OpenKernelOtherEntry i → ℂ) : BandMatrix W ℓ :=
  fun j k ↦ if h : OpenAdjacent j.1 k.1 then
    if h' : ¬IsRetainedOpenDiagonal i ⟨(j,k),h⟩ then x ⟨⟨(j,k),h⟩,h'⟩ else 0
  else 0

theorem continuous_assembleOpenKernelOther (i : Site W ℓ) :
    Continuous (assembleOpenKernelOther i) := by
  apply continuous_matrix
  intro j k
  by_cases h : OpenAdjacent j.1 k.1
  · by_cases h' : ¬IsRetainedOpenDiagonal i ⟨(j,k),h⟩
    · simpa only [assembleOpenKernelOther, dite_eq_left h, dite_eq_left h'] using
        continuous_apply (⟨⟨(j,k),h⟩,h'⟩ : OpenKernelOtherEntry i)
    · simpa only [assembleOpenKernelOther, dite_eq_left h, dite_eq_right h'] using
        (continuous_const (y := (0 : ℂ)))
  · simpa only [assembleOpenKernelOther, dite_eq_right h] using (continuous_const (y := (0 : ℂ)))

def assembleOpenKernelSplit (i : Site W ℓ)
    (p : (DeletedSite i → ℂ) × (OpenKernelOtherEntry i → ℂ)) : BandMatrix W ℓ :=
  assembleOpenKernelOther i p.2 + Matrix.diagonal (extendAtZero i p.1)

theorem continuous_assembleOpenKernelSplit (i : Site W ℓ) :
    Continuous (assembleOpenKernelSplit i) := by
  apply ((continuous_assembleOpenKernelOther i).comp continuous_snd).add
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro j
  by_cases h : j ≠ i
  · simp only [extendAtZero, dite_eq_left h]
    exact (continuous_apply (⟨j,h⟩ : DeletedSite i)).comp continuous_fst
  · simp only [extendAtZero, dite_eq_right h]
    exact continuous_const

theorem assembleOpenKernelSplit_splitOpenKernelDiagonal (i : Site W ℓ)
    (x : OpenDirectedEntry W ℓ → ℂ) :
    assembleOpenKernelSplit i (splitOpenKernelDiagonal i x) = assembleOpen x := by
  ext j k
  by_cases h : j = k
  · subst k
    let hj : OpenAdjacent j.1 j.1 := Or.inl rfl
    by_cases hi : j = i
    · subst j
      have hd : ¬IsRetainedOpenDiagonal i ⟨(i,i),hj⟩ := by simp [IsRetainedOpenDiagonal]
      simp only [assembleOpenKernelSplit, Matrix.add_apply, Matrix.diagonal_apply_eq,
        extendAtZero_at_removed, assembleOpenKernelOther, dite_eq_left hj, dite_eq_left hd,
        add_zero, assembleOpen]
      rfl
    · have hd : IsRetainedOpenDiagonal i ⟨(j,j),hj⟩ := ⟨rfl,hi⟩
      simp only [assembleOpenKernelSplit, Matrix.add_apply, Matrix.diagonal_apply_eq,
        extendAtZero, dite_eq_left hi, assembleOpenKernelOther, dite_eq_left hj, dite_eq_right (not_not.mpr hd),
        zero_add, assembleOpen]
      rfl
  · by_cases hs : OpenAdjacent j.1 k.1
    · have hd : ¬IsRetainedOpenDiagonal i ⟨(j,k),hs⟩ := fun hd ↦ h hd.1
      simp only [assembleOpenKernelSplit, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
        add_zero, assembleOpenKernelOther, dite_eq_left hs, dite_eq_left hd, assembleOpen]
      rfl
    · simp only [assembleOpenKernelSplit, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
        add_zero, assembleOpenKernelOther, dite_eq_right hs, assembleOpen]

theorem openMatrixLaw_eq_map_openKernelSplit (i : Site W ℓ) :
    openMatrixLaw W ℓ =
      ((Measure.pi (fun _ : DeletedSite i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W))).map (assembleOpenKernelSplit i) := by
  have he : assembleOpenKernelSplit i ∘ splitOpenKernelDiagonal i = assembleOpen (W := W) (ℓ := ℓ) :=
    funext (assembleOpenKernelSplit_splitOpenKernelDiagonal i)
  rw [openMatrixLaw, ← map_splitOpenKernelDiagonal i,
    Measure.map_map (continuous_assembleOpenKernelSplit i).measurable (splitOpenKernelDiagonal i).measurable,
    he]

end NHBandPoisson
