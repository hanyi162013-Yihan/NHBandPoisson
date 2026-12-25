module

public import NHBandPoisson.SchurFlagSupportedSplit
public import NHBandPoisson.SchurFlagRingChart

/-! Reindexing the actual band law and splitting its selected pivots
preserves the independent coordinates used in the coarea formula. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}
variable (S : R → R → Prop) [DecidableRel S]

def assembleSchurFlagSupportedRows (p : ∀ r : R, SchurFlagActiveLabel S r → ℂ) : Matrix R R ℂ :=
  .of fun i j ↦ if h : S i j then p i ⟨j,h⟩ else 0

omit [DecidableEq R] in
theorem measurable_assembleSchurFlagSupportedRows :
    Measurable (assembleSchurFlagSupportedRows S) := by
  apply (continuous_matrix ?_).measurable
  intro i j
  by_cases h : S i j
  · simp only [assembleSchurFlagSupportedRows,Matrix.of_apply,dite_eq_left h]
    exact (continuous_apply (⟨j,h⟩ : SchurFlagActiveLabel S i)).comp (continuous_apply i)
  · simp only [assembleSchurFlagSupportedRows,Matrix.of_apply,dite_eq_right h]
    exact continuous_const

omit [Fintype R] [DecidableRel S] in
theorem measurable_schurFlagJoinSupportedRows (q : SchurFlagSupportedPivots (k := k) S) :
    Measurable (schurFlagJoinSupportedRows S q) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro j
  unfold schurFlagJoinSupportedRows
  cases (schurFlagSupportedRowEquiv S q r).symm j with
  | inl a => exact (measurable_pi_apply a).comp ((measurable_pi_apply r).comp measurable_fst)
  | inr a => exact (measurable_pi_apply a).comp ((measurable_pi_apply r).comp measurable_snd)

theorem measurePreserving_schurFlagJoinSupportedRows
    (q : SchurFlagSupportedPivots (k := k) S) (μ : Measure ℂ) [SigmaFinite μ] :
    MeasurePreserving (schurFlagJoinSupportedRows S q)
      ((Measure.pi (fun _ : R ↦ Measure.pi (fun _ : Fin k ↦ μ))).prod
        (Measure.pi (fun r : R ↦ Measure.pi (fun _ : SchurFlagFreeLabel S q r ↦ μ))))
      (Measure.pi (fun r : R ↦ Measure.pi (fun _ : SchurFlagActiveLabel S r ↦ μ))) := by
  have h := measurePreserving_schurFlagSplitSupportedRows S q μ
  have hm := measurable_schurFlagJoinSupportedRows S q
  refine ⟨hm,?_⟩
  rw [← h.map_eq,Measure.map_map hm h.measurable]
  have he : schurFlagJoinSupportedRows S q ∘ schurFlagSplitSupportedRows S q = id :=
    funext (schurFlagJoinSupportedRows_split S q)
  rw [he,Measure.map_id]

omit [Fintype R] in
theorem assembleSchurFlagSupportedRows_join
    (q : SchurFlagSupportedPivots (k := k) S)
    (p : SchurFlagRows R k × SchurFlagFreeRows S q) :
    assembleSchurFlagSupportedRows S (schurFlagJoinSupportedRows S q p) =
      schurFlagFreeMatrix S q p.2 +
        schurFlagInsertPivots (schurFlagSupportedPivotEmbedding S q) p.1 := by
  ext i j
  by_cases h : S i j
  · simp only [assembleSchurFlagSupportedRows,Matrix.of_apply,dite_eq_left h]
    exact schurFlagJoinSupportedRows_apply S q p i ⟨j,h⟩
  · have hp : j ∉ range (schurFlagSupportedPivotEmbedding S q i) := by
      rintro ⟨a,rfl⟩
      exact h (q i a).property
    simp only [assembleSchurFlagSupportedRows,Matrix.of_apply,dite_eq_right h,
      Matrix.add_apply,schurFlagFreeMatrix_apply_unsupported S q p.2 i j h,
      schurFlagInsertPivots_apply_free _ _ _ _ hp,add_zero]

variable {W L : ℕ}

def schurFlagReindexedRingSupport (d : R ≃ Site W L) (r s : R) : Prop :=
  Adjacent (d r).1 (d s).1

instance (d : R ≃ Site W L) : DecidableRel (schurFlagReindexedRingSupport d) :=
  fun r s ↦ inferInstanceAs (Decidable (Adjacent (d r).1 (d s).1))

private def schurFlagRingRowsIndex (d : R ≃ Site W L) :
    (Σ r : R, SchurFlagActiveLabel (schurFlagReindexedRingSupport d) r) ≃ DirectedEntry W L where
  toFun p := ⟨(d p.1,d p.2.val),p.2.property⟩
  invFun p := ⟨d.symm p.val.1,⟨d.symm p.val.2,by
    simpa only [schurFlagReindexedRingSupport,Equiv.apply_symm_apply] using p.property⟩⟩
  left_inv p := by
    rcases p with ⟨r,j,hj⟩
    exact Sigma.subtype_ext (d.symm_apply_apply r) (d.symm_apply_apply j)
  right_inv p := by apply Subtype.ext; simp

omit [DecidableEq R] in
/-- The sample law on a reindexed ring is the product law on the
supported rows, followed by zero filling. -/
theorem map_matrixLaw_schurFlagReindex (d : R ≃ Site W L) :
    (matrixLaw W L).map (fun A ↦ A.submatrix d d) =
      (Measure.pi (fun r : R ↦ Measure.pi (fun _ : SchurFlagActiveLabel
        (schurFlagReindexedRingSupport d) r ↦ entryLaw W))).map
          (assembleSchurFlagSupportedRows (schurFlagReindexedRingSupport d)) := by
  let S := schurFlagReindexedRingSupport d
  let e := schurFlagRingRowsIndex d
  let t := MeasurableEquiv.piCongrLeft (fun _ : Σ r : R, SchurFlagActiveLabel S r ↦ ℂ) e.symm
  let c := MeasurableEquiv.piCurry (fun (r : R) (_ : SchurFlagActiveLabel S r) ↦ ℂ)
  have ht := measurePreserving_piCongrLeft
    (fun _ : Σ r : R, SchurFlagActiveLabel S r ↦ entryLaw W) e.symm
  have hc := measurePreserving_piCurry (fun (r : R) (_ : SchurFlagActiveLabel S r) ↦ entryLaw W)
  have hMap := hc.comp ht
  have hFun :
      (fun A : BandMatrix W L ↦ A.submatrix d d) ∘ assemble =
        (assembleSchurFlagSupportedRows S) ∘ (c ∘ t) := by
    funext a
    ext r j
    by_cases h : S r j
    · change (assemble a) (d r) (d j) =
        assembleSchurFlagSupportedRows S (c (t a)) r j
      simp only [assemble,show Adjacent (d r).1 (d j).1 from h,dite_eq_left h,
        assembleSchurFlagSupportedRows,Matrix.of_apply]
      change a _ = t a ⟨r,⟨j,h⟩⟩
      rw [piCongrLeft_complex_apply e]
      rfl
    · change (assemble a) (d r) (d j) = assembleSchurFlagSupportedRows S (c (t a)) r j
      simp only [assemble,dite_eq_right (show ¬Adjacent (d r).1 (d j).1 from h),dite_eq_right h,
        assembleSchurFlagSupportedRows,Matrix.of_apply]
  have hm : Measurable (fun A : BandMatrix W L ↦ A.submatrix d d) :=
    (continuous_id.matrix_submatrix _ _).measurable
  rw [matrixLaw,Measure.map_map hm (continuous_assemble W L).measurable,hFun]
  rw [← Measure.map_map (measurable_assembleSchurFlagSupportedRows S) hMap.measurable,sampleLaw,hMap.map_eq]

variable {m : ℕ}

theorem measurePreserving_schurFlagPivotCoordinates (μ : Measure ℂ) [SigmaFinite μ] :
    MeasurePreserving (schurFlagPivotCoordinates k m)
      (Measure.pi (fun _ : Fin k ⊕ Fin m ↦ Measure.pi (fun _ : Fin k ↦ μ)))
      (Measure.pi (fun _ : SchurFlagChartIndex k m ↦ μ)) := by
  let e := (schurFlagChartEntryEquiv k m).trans (Equiv.sigmaEquivProd (Fin k ⊕ Fin m) (Fin k)).symm
  let p := MeasurableEquiv.piCongrLeft (fun _ : SchurFlagChartIndex k m ↦ ℂ) e.symm
  let c := MeasurableEquiv.piCurry (fun (_ : Fin k ⊕ Fin m) (_ : Fin k) ↦ ℂ)
  have hc := (measurePreserving_piCurry (fun (_ : Fin k ⊕ Fin m) (_ : Fin k) ↦ μ)).symm
  have hp := measurePreserving_piCongrLeft (fun _ : SchurFlagChartIndex k m ↦ μ) e.symm
  have hFun : (schurFlagPivotCoordinates k m : SchurFlagRows (Fin k ⊕ Fin m) k → _) = p ∘ c.symm := by
    funext v i
    change v (schurFlagChartEntryEquiv k m i).1 (schurFlagChartEntryEquiv k m i).2 = p (c.symm v) i
    rw [piCongrLeft_complex_apply e]
    rfl
  rw [hFun]
  exact hp.comp hc

/-- Assembling the split pivot and free entries in their original support. -/
def schurFlagSplitMatrix
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S)
    (p : SchurFlagChartCoordinates k m × SchurFlagFreeRows S q) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ :=
  schurFlagFreeMatrix S q p.2 + schurFlagInsertPivots (schurFlagSupportedPivotEmbedding S q)
    ((schurFlagPivotCoordinates k m).symm p.1)

theorem measurable_schurFlagSplitMatrix
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) :
    Measurable (schurFlagSplitMatrix S q) := by
  let f := (schurFlagPivotCoordinates k m).symm.toLinearMap.toContinuousLinearMap
  have hf : Measurable (fun p : SchurFlagChartCoordinates k m × SchurFlagFreeRows S q ↦
      ((schurFlagPivotCoordinates k m).symm p.1,p.2)) :=
    (f.continuous.measurable.comp measurable_fst).prodMk measurable_snd
  have hm := (measurable_assembleSchurFlagSupportedRows S).comp
    ((measurable_schurFlagJoinSupportedRows S q).comp hf)
  convert hm using 1
  funext p
  change schurFlagSplitMatrix S q p =
    assembleSchurFlagSupportedRows S
      (schurFlagJoinSupportedRows S q ((schurFlagPivotCoordinates k m).symm p.1,p.2))
  exact (assembleSchurFlagSupportedRows_join S q ((schurFlagPivotCoordinates k m).symm p.1,p.2)).symm

/-- The reindexed ring law in the pivot and free matrix coordinates
used by the Schur chart coarea theorem. -/
theorem map_matrixLaw_schurFlagSplit
    (d : (Fin k ⊕ Fin m) ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d)) :
    let S := schurFlagReindexedRingSupport d
    (matrixLaw W L).map (fun A ↦ A.submatrix d d) =
      ((Measure.pi (fun _ : SchurFlagChartIndex k m ↦ entryLaw W)).prod
        (Measure.pi (fun r ↦ Measure.pi (fun _ : SchurFlagFreeLabel S q r ↦ entryLaw W)))).map
          (schurFlagSplitMatrix S q) := by
  intro S
  let P := SchurFlagRows (Fin k ⊕ Fin m) k
  let F := SchurFlagFreeRows S q
  let f : P × F → SchurFlagChartCoordinates k m × F :=
    Prod.map (schurFlagPivotCoordinates k m) id
  let μ := entryLaw W
  let τ := (Measure.pi (fun _ : Fin k ⊕ Fin m ↦ Measure.pi (fun _ : Fin k ↦ μ))).prod
    (Measure.pi (fun r ↦ Measure.pi (fun _ : SchurFlagFreeLabel S q r ↦ μ)))
  let ν := (Measure.pi (fun _ : SchurFlagChartIndex k m ↦ μ)).prod
    (Measure.pi (fun r ↦ Measure.pi (fun _ : SchurFlagFreeLabel S q r ↦ μ)))
  have hm : MeasurePreserving f τ ν :=
    (measurePreserving_schurFlagPivotCoordinates μ).prod (MeasurePreserving.id _)
  have hj := measurePreserving_schurFlagJoinSupportedRows S q μ
  have hJ : assembleSchurFlagSupportedRows S ∘ schurFlagJoinSupportedRows S q =
      schurFlagSplitMatrix S q ∘ f := by
    funext p
    rw [Function.comp_apply,Function.comp_apply,assembleSchurFlagSupportedRows_join]
    simp only [schurFlagSplitMatrix,f,Prod.map_fst,Prod.map_snd,id_eq,LinearEquiv.symm_apply_apply]
  rw [map_matrixLaw_schurFlagReindex d]
  change (Measure.pi (fun r : Fin k ⊕ Fin m ↦
    Measure.pi (fun _ : SchurFlagActiveLabel S r ↦ μ))).map (assembleSchurFlagSupportedRows S) =
    ν.map (schurFlagSplitMatrix S q)
  rw [← hj.map_eq,Measure.map_map (measurable_assembleSchurFlagSupportedRows S) hj.measurable,
    hJ,← Measure.map_map (measurable_schurFlagSplitMatrix S q) hm.measurable,hm.map_eq]

end NHBandPoisson
