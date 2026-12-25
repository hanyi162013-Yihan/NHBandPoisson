module

public import NHBandPoisson.SchurFlagPivotTransport
public import NHBandPoisson.ProductGaussianSlices

/-! Coordinate splitting into a supported row's selected pivots and the
remaining independent Gaussian entries. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}
variable (S : R → R → Prop) [DecidableRel S]

abbrev SchurFlagActiveLabel (r : R) := {j : R // S r j}
abbrev SchurFlagSupportedPivots := ∀ r : R, Fin k ↪ SchurFlagActiveLabel S r

abbrev SchurFlagFreeLabel (q : SchurFlagSupportedPivots (k := k) S) (r : R) :=
  {j : SchurFlagActiveLabel S r // j ∉ range (q r)}

abbrev SchurFlagFreeRows (q : SchurFlagSupportedPivots (k := k) S) :=
  ∀ r : R, SchurFlagFreeLabel S q r → ℂ

def schurFlagSupportedPivotEmbedding (q : SchurFlagSupportedPivots (k := k) S) (r : R) :
    Fin k ↪ R :=
  (q r).trans (Function.Embedding.subtype _)

def schurFlagSupportedRowEquiv (q : SchurFlagSupportedPivots (k := k) S) (r : R) :
    Fin k ⊕ SchurFlagFreeLabel S q r ≃ SchurFlagActiveLabel S r :=
  ((Equiv.ofInjective (q r) (q r).injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j ↦ j ∈ range (q r)))

omit [Fintype R] [DecidableRel S] in
@[simp] theorem schurFlagSupportedRowEquiv_inl
    (q : SchurFlagSupportedPivots (k := k) S) (r : R) (j : Fin k) :
    schurFlagSupportedRowEquiv S q r (.inl j) = q r j := rfl

omit [Fintype R] [DecidableRel S] in
@[simp] theorem schurFlagSupportedRowEquiv_inr
    (q : SchurFlagSupportedPivots (k := k) S) (r : R) (j : SchurFlagFreeLabel S q r) :
    schurFlagSupportedRowEquiv S q r (.inr j) = j.val := rfl

/-- The chart's affine matrix consisting of its free entries, with zeros
at every pivot and every unsupported entry. -/
def schurFlagFreeMatrix (q : SchurFlagSupportedPivots (k := k) S) :
    SchurFlagFreeRows S q →ₗ[ℂ] Matrix R R ℂ where
  toFun b := .of fun r j ↦ if h : S r j then
    if hj : (⟨j,h⟩ : SchurFlagActiveLabel S r) ∈ range (q r) then 0 else b r ⟨⟨j,h⟩,hj⟩
    else 0
  map_add' b c := by
    ext r j
    by_cases hj : S r j
    · by_cases hp : (⟨j,hj⟩ : SchurFlagActiveLabel S r) ∈ range (q r)
      · simp only [Matrix.of_apply,Matrix.add_apply,dite_eq_left hj,dite_eq_left hp,add_zero]
      · simp only [Matrix.of_apply,Matrix.add_apply,dite_eq_left hj,dite_eq_right hp,Pi.add_apply]
    · simp only [Matrix.of_apply,Matrix.add_apply,dite_eq_right hj,add_zero]
  map_smul' c b := by
    ext r j
    by_cases hj : S r j
    · by_cases hp : (⟨j,hj⟩ : SchurFlagActiveLabel S r) ∈ range (q r)
      · simp only [Matrix.of_apply,Matrix.smul_apply,dite_eq_left hj,dite_eq_left hp,smul_zero]
      · simp only [Matrix.of_apply,Matrix.smul_apply,dite_eq_left hj,dite_eq_right hp,
          Pi.smul_apply,RingHom.id_apply]
    · simp only [Matrix.of_apply,Matrix.smul_apply,dite_eq_right hj,smul_zero]

omit [Fintype R] in
@[simp] theorem schurFlagFreeMatrix_apply_unsupported
    (q : SchurFlagSupportedPivots (k := k) S) (b : SchurFlagFreeRows S q)
    (r j : R) (h : ¬ S r j) :
    schurFlagFreeMatrix S q b r j = 0 := by
  simp [schurFlagFreeMatrix,h]

omit [Fintype R] in
@[simp] theorem schurFlagFreeMatrix_apply_pivot
    (q : SchurFlagSupportedPivots (k := k) S) (b : SchurFlagFreeRows S q)
    (r : R) (i : Fin k) :
    schurFlagFreeMatrix S q b r (schurFlagSupportedPivotEmbedding S q r i) = 0 := by
  have h := (q r i).property
  simp [schurFlagFreeMatrix,schurFlagSupportedPivotEmbedding,h]

omit [Fintype R] in
@[simp] theorem schurFlagFreeMatrix_apply_free
    (q : SchurFlagSupportedPivots (k := k) S) (b : SchurFlagFreeRows S q)
    (r : R) (j : SchurFlagFreeLabel S q r) :
    schurFlagFreeMatrix S q b r j.val.val = b r j := by
  simp only [schurFlagFreeMatrix,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    dite_eq_left j.val.property,dite_eq_right j.property]

def schurFlagJoinSupportedRows (q : SchurFlagSupportedPivots (k := k) S)
    (p : SchurFlagRows R k × SchurFlagFreeRows S q) :
    ∀ r : R, SchurFlagActiveLabel S r → ℂ :=
  fun r j ↦ Sum.elim (p.1 r) (p.2 r) ((schurFlagSupportedRowEquiv S q r).symm j)

omit [Fintype R] in
theorem schurFlagJoinSupportedRows_apply
    (q : SchurFlagSupportedPivots (k := k) S)
    (p : SchurFlagRows R k × SchurFlagFreeRows S q)
    (r : R) (j : SchurFlagActiveLabel S r) :
    schurFlagJoinSupportedRows S q p r j =
      (schurFlagFreeMatrix S q p.2 + schurFlagInsertPivots
        (schurFlagSupportedPivotEmbedding S q) p.1) r j.val := by
  obtain ⟨i,rfl⟩ := (schurFlagSupportedRowEquiv S q r).surjective j
  cases i with
  | inl i =>
    simp only [schurFlagJoinSupportedRows, Equiv.symm_apply_apply, Sum.elim_inl]
    rw [Matrix.add_apply]
    change p.1 r i = schurFlagFreeMatrix S q p.2 r (schurFlagSupportedPivotEmbedding S q r i) +
      schurFlagInsertPivots (schurFlagSupportedPivotEmbedding S q) p.1 r
        (schurFlagSupportedPivotEmbedding S q r i)
    simp
  | inr j =>
    simp only [schurFlagJoinSupportedRows, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [Matrix.add_apply]
    have h : j.val.val ∉ range (schurFlagSupportedPivotEmbedding S q r) := by
      rintro ⟨i,hi⟩
      exact j.property ⟨i,Subtype.ext hi⟩
    change p.2 r j = schurFlagFreeMatrix S q p.2 r j.val.val +
      schurFlagInsertPivots (schurFlagSupportedPivotEmbedding S q) p.1 r j.val.val
    simp [h]

/-- Splitting pivots from free entries is a permutation of the independent
supported entries. -/
def schurFlagSupportedSplitIndex (q : SchurFlagSupportedPivots (k := k) S) :
    ((Σ _ : R, Fin k) ⊕ (Σ r : R, SchurFlagFreeLabel S q r)) ≃
      (Σ r : R, SchurFlagActiveLabel S r) :=
  (Equiv.sigmaSumDistrib (fun _ : R ↦ Fin k) (SchurFlagFreeLabel S q)).symm.trans
    (Equiv.sigmaCongrRight (schurFlagSupportedRowEquiv S q))

def schurFlagSplitSupportedRows (q : SchurFlagSupportedPivots (k := k) S)
    (p : ∀ r : R, SchurFlagActiveLabel S r → ℂ) :
    SchurFlagRows R k × SchurFlagFreeRows S q :=
  (fun r i ↦ p r (q r i),fun r i ↦ p r i.val)

set_option maxHeartbeats 1000000 in
theorem measurePreserving_schurFlagSplitSupportedRows
    (q : SchurFlagSupportedPivots (k := k) S) (μ : Measure ℂ) [SigmaFinite μ] :
    MeasurePreserving (schurFlagSplitSupportedRows S q)
      (Measure.pi (fun r : R ↦ Measure.pi (fun _ : SchurFlagActiveLabel S r ↦ μ)))
      ((Measure.pi (fun _ : R ↦ Measure.pi (fun _ : Fin k ↦ μ))).prod
        (Measure.pi (fun r : R ↦ Measure.pi (fun _ : SchurFlagFreeLabel S q r ↦ μ)))) := by
  let I := ((Σ _ : R, Fin k) ⊕ (Σ r : R, SchurFlagFreeLabel S q r))
  let e := schurFlagSupportedSplitIndex S q
  let c := MeasurableEquiv.piCurry (fun (_ : R) (_ : _) ↦ ℂ :
    ∀ r : R, SchurFlagActiveLabel S r → Type)
  let d := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) e.symm
  let t := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ↦ ℂ)
  let u := MeasurableEquiv.piCurry (fun (_ : R) (_ : Fin k) ↦ ℂ)
  let v := MeasurableEquiv.piCurry (fun (_ : R) (_ : _) ↦ ℂ :
    ∀ r : R, SchurFlagFreeLabel S q r → Type)
  have hc := (measurePreserving_piCurry (fun (r : R) (_ : SchurFlagActiveLabel S r) ↦ μ)).symm
  have hd := measurePreserving_piCongrLeft (fun _ : I ↦ μ) e.symm
  have ht := measurePreserving_sumPiEquivProdPi (fun _ : I ↦ μ)
  have hu := measurePreserving_piCurry (fun (_ : R) (_ : Fin k) ↦ μ)
  have hv := measurePreserving_piCurry (fun (r : R) (_ : SchurFlagFreeLabel S q r) ↦ μ)
  have hMap := (hu.prod hv).comp (ht.comp (hd.comp hc))
  have hFun : schurFlagSplitSupportedRows S q = (Prod.map u v) ∘ t ∘ d ∘ c.symm := by
    funext y
    apply Prod.ext
    · funext r i
      change y r (q r i) = d (c.symm y) (.inl ⟨r,i⟩)
      rw [piCongrLeft_complex_apply e]
      rfl
    · funext r j
      change y r j.val = d (c.symm y) (.inr ⟨r,j⟩)
      rw [piCongrLeft_complex_apply e]
      rfl
  rw [hFun]
  exact hMap

omit [Fintype R] [DecidableRel S] in
theorem schurFlagJoinSupportedRows_split
    (q : SchurFlagSupportedPivots (k := k) S)
    (p : ∀ r : R, SchurFlagActiveLabel S r → ℂ) :
    schurFlagJoinSupportedRows S q (schurFlagSplitSupportedRows S q p) = p := by
  funext r j
  obtain ⟨i,rfl⟩ := (schurFlagSupportedRowEquiv S q r).surjective j
  change Sum.elim _ _ ((schurFlagSupportedRowEquiv S q r).symm
    (schurFlagSupportedRowEquiv S q r i)) = _
  rw [Equiv.symm_apply_apply]
  cases i <;> rfl

omit [Fintype R] [DecidableRel S] in
theorem schurFlagSplitSupportedRows_join
    (q : SchurFlagSupportedPivots (k := k) S)
    (p : SchurFlagRows R k × SchurFlagFreeRows S q) :
    schurFlagSplitSupportedRows S q (schurFlagJoinSupportedRows S q p) = p := by
  apply Prod.ext
  · funext r i
    change Sum.elim (p.1 r) (p.2 r)
      ((schurFlagSupportedRowEquiv S q r).symm ((schurFlagSupportedRowEquiv S q r) (.inl i))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · funext r j
    change Sum.elim (p.1 r) (p.2 r)
      ((schurFlagSupportedRowEquiv S q r).symm ((schurFlagSupportedRowEquiv S q r) (.inr j))) = _
    rw [Equiv.symm_apply_apply]
    rfl

end NHBandPoisson
