module

public import NHBandPoisson.PoissonDirectionReadout

/-! Reflection invariance of the ordinary path. Reflecting both source and
observation block preserves the distribution of the central fraction. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem directionOpenAdjacent_rev (a b : Fin n) :
    OpenAdjacent a.rev b.rev ↔ OpenAdjacent a b := by
  simp only [OpenAdjacent,Fin.ext_iff,Fin.val_rev]
  omega

def directionReverseSite (W n : ℕ) : Equiv.Perm (Site W n) :=
  Equiv.prodCongr Fin.revPerm (Equiv.refl _)

def directionReverse (X : BandMatrix W n) :=
  X.submatrix (directionReverseSite W n) (directionReverseSite W n)

theorem directionReverse_law (W n : ℕ) :
    MeasurePreserving (directionReverse (W:=W) (n:=n)) (openMatrixLaw W n) (openMatrixLaw W n) := by
  let τ := directionReverseSite W n
  let e : OpenDirectedEntry W n ↪ OpenDirectedEntry W n :=
    ⟨fun j ↦ ⟨(τ j.val.1,τ j.val.2),(directionOpenAdjacent_rev _ _).mpr j.property⟩,
      fun j k h ↦ Subtype.ext (Prod.ext (τ.injective (congrArg (fun t ↦ t.val.1) h))
        (τ.injective (congrArg (fun t ↦ t.val.2) h)))⟩
  let F (x : OpenDirectedEntry W n → ℂ) := fun j ↦ x (e j)
  have hF : MeasurePreserving F (openSampleLaw W n) (openSampleLaw W n) :=
    measurePreserving_pi_restrict_embedding e _
  have he : directionReverse ∘ assembleOpen = assembleOpen ∘ F := by
    funext x
    ext i j
    change assembleOpen x (τ i) (τ j) = assembleOpen (F x) i j
    have hij : OpenAdjacent (τ i).1 (τ j).1 ↔ OpenAdjacent i.1 j.1 :=
      directionOpenAdjacent_rev _ _
    by_cases h : OpenAdjacent i.1 j.1
    · simp only [assembleOpen,dite_eq_left h,dite_eq_left (hij.mpr h)]
      rfl
    · simp [assembleOpen,h,mt hij.mp h]
  have hm : Measurable (directionReverse (W:=W) (n:=n)) :=
    (continuous_id.matrix_submatrix τ τ).measurable
  refine ⟨hm,?_⟩
  rw [openMatrixLaw,Measure.map_map hm (continuous_assembleOpen _ _).measurable,he,
    ← Measure.map_map (continuous_assembleOpen _ _).measurable hF.measurable,hF.map_eq]

theorem directionReverse_energy (i : Site W n) (a : Fin n) (w : ℂ) (X : BandMatrix W n) :
    directionEnergy w (revisedCoreOpenWindow i a w (directionReverse X)) =
      directionEnergy w (revisedCoreOpenWindow (i.1.rev,i.2) a.rev w X) := by
  let τ := directionReverseSite W n
  let v := revisedCoreColumn X w (i.1.rev,i.2)
  have he : revisedCoreColumn (directionReverse X) w i = v ∘ τ := by
    rw [revisedCoreColumn,directionReverse,shiftedBandMatrix_submatrix_perm,
      Matrix.inv_submatrix_equiv]
    rfl
  let e : OpenNeighborBlock a ≃ OpenNeighborBlock a.rev :=
    ⟨fun j ↦ ⟨j.val.rev,(directionOpenAdjacent_rev _ _).mpr j.property⟩,
      fun j ↦ ⟨j.val.rev,by
        have hh := (directionOpenAdjacent_rev _ _).mpr j.property
        rwa [Fin.rev_rev] at hh⟩,
      fun j ↦ Subtype.ext (Fin.rev_rev j.val),fun j ↦ Subtype.ext (Fin.rev_rev j.val)⟩
  have hm : openKernelNeighborMass (v ∘ τ) a = openKernelNeighborMass v a.rev :=
    e.sum_comp (fun j ↦ blockMass v j.val)
  simp only [revisedCoreOpenWindow,he,directionWindow_energy,hm]
  rfl

theorem directionReverse_event (i : Site W n) (a : Fin n) (w : ℂ) (c : ℝ) :
    openMatrixLaw W n {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} =
    openMatrixLaw W n {X | 1-c < directionEnergy w
      (revisedCoreOpenWindow (i.1.rev,i.2) a.rev w X)} := by
  have hs : MeasurableSet {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} :=
    measurableSet_lt measurable_const ((measurable_directionEnergy w).comp
      (measurable_directionColumn (Function.Embedding.refl _) i a w))
  rw [← (directionReverse_law W n).measure_preimage hs.nullMeasurableSet]
  simp only [preimage_ofPred_eq,directionReverse_energy]

end NHBandPoisson

