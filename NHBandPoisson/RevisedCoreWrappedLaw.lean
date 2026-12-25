module

public import NHBandPoisson.RevisedCoreArcGeometry
public import NHBandPoisson.SharedIntervalGreenComparison
public import NHBandPoisson.OpenResolventColumnSymmetry

/-! A consecutive subpath of a ring is restricted in cyclic order and
then cut in its own coordinates. This keeps any internal bond across
residue zero. A full circuit requires a cut between its last and first
blocks. On a proper subpath the principal submatrix already has the
ordinary path law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {W L n : ℕ}

/-- Site `(j,a)` on the path is site `((s+j) % L,a)` on the ring. -/
def revisedCoreWrappedEmbedding (W : ℕ) (s : Fin L) (hn : n ≤ L) : Site W n ↪ Site W L :=
  let : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) s.isLt).ne'⟩
  (RevisedCoreArc.cyclic s hn).site W

theorem revisedCoreWrappedEmbedding_val (s : Fin L) (hn : n ≤ L) (i : Site W n) :
    (revisedCoreWrappedEmbedding W s hn i).1.val = (s.val + i.1.val) % L ∧
    (revisedCoreWrappedEmbedding W s hn i).2 = i.2 := by
  let : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) s.isLt).ne'⟩
  refine ⟨?_,rfl⟩
  change (boxIntervalBlockEmbedding 0 (show 0+n ≤ L by omega) i.1 + s).val = _
  rw [Fin.val_add,add_comm s.val]
  simp only [boxIntervalBlockEmbedding,Function.Embedding.coeFn_mk,Nat.zero_add]

theorem revisedCoreWrappedEmbedding_rotate [NeZero L] (s : Fin L) (hn : n ≤ L) (i : Site W n) :
    revisedCoreWrappedEmbedding W s hn i =
      ringBlockRotation W s (boxIntervalSiteEmbedding W 0 (show 0+n ≤ L by omega) i) := rfl

theorem revisedCoreWrapped_rotationLaw (W : ℕ) [NeZero L] (s : Fin L) :
    MeasurePreserving (fun X : BandMatrix W L ↦
      X.submatrix (ringBlockRotation W s) (ringBlockRotation W s)) (matrixLaw W L) (matrixLaw W L) :=
  ⟨(continuous_id.matrix_submatrix _ _).measurable,matrixLaw_map_blockRotation W s⟩

theorem revisedCoreWrapped_cut_eq [NeZero L] (s : Fin L) (hn : n ≤ L) (X : BandMatrix W L) :
    let e := revisedCoreWrappedEmbedding W s hn
    let p := boxIntervalSiteEmbedding W 0 (show 0+n ≤ L by omega)
    let t := ringBlockRotation W s
    cutPeriodicWrap (X.submatrix e e) = (cutPeriodicWrap (X.submatrix t t)).submatrix p p := by
  intro e p t
  ext i j
  have h : OpenAdjacent (p i).1 (p j).1 ↔ OpenAdjacent i.1 j.1 :=
    openAdjacent_boxInterval_iff 0 (by omega : 0+n ≤ L) _ _
  simp only [cutPeriodicWrap,Matrix.submatrix_apply,h]
  rfl

/-- The restricted and cut matrix has precisely the ordinary path law,
including at length `n=L`. -/
theorem revisedCoreWrapped_pathLaw (W : ℕ) (s : Fin L) (hn : n ≤ L) :
    let e := revisedCoreWrappedEmbedding W s hn
    MeasurePreserving (fun X : BandMatrix W L ↦ cutPeriodicWrap (X.submatrix e e))
      (matrixLaw W L) (openMatrixLaw W n) := by
  let : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) s.isLt).ne'⟩
  let p := boxIntervalSiteEmbedding W 0 (show 0+n ≤ L by omega)
  let t := ringBlockRotation W s
  have hQ : MeasurePreserving (fun X : BandMatrix W L ↦ X.submatrix p p)
      (openMatrixLaw W L) (openMatrixLaw W n) :=
    ⟨(continuous_id.matrix_submatrix p p).measurable,openMatrixLaw_map_boxInterval W 0 _⟩
  have hcut : MeasurePreserving (cutPeriodicWrap (W:=W) (ℓ:=L)) (matrixLaw W L) (openMatrixLaw W L) :=
    ⟨(continuous_cutPeriodicWrap W L).measurable,matrixLaw_map_cutPeriodicWrap W L⟩
  intro e
  rw [show (fun X : BandMatrix W L ↦ cutPeriodicWrap (X.submatrix e e)) =
      (fun X ↦ (cutPeriodicWrap (X.submatrix t t)).submatrix p p)
    from funext (revisedCoreWrapped_cut_eq s hn)]
  exact hQ.comp (hcut.comp (revisedCoreWrapped_rotationLaw W s))

theorem revisedCoreWrapped_proper_ae (W : ℕ) (s : Fin L) (hn : n < L) :
    let e := revisedCoreWrappedEmbedding W s hn.le
    ∀ᵐ X ∂matrixLaw W L, cutPeriodicWrap (X.submatrix e e) = X.submatrix e e := by
  let : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) s.isLt).ne'⟩
  have h := ae_cutPeriodicWrap_intervalRestriction_eq (W:=W) 0 (by omega : 0+n ≤ L) hn
  filter_upwards [(revisedCoreWrapped_rotationLaw W s).quasiMeasurePreserving.ae h] with X hX
  exact (revisedCoreWrapped_cut_eq s hn.le X).trans hX

theorem revisedCoreWrapped_principalLaw (W : ℕ) (s : Fin L) (hn : n < L) :
    let e := revisedCoreWrappedEmbedding W s hn.le
    MeasurePreserving (fun X : BandMatrix W L ↦ X.submatrix e e) (matrixLaw W L) (openMatrixLaw W n) := by
  intro e
  exact ⟨(continuous_id.matrix_submatrix e e).measurable,
    (Measure.map_congr (revisedCoreWrapped_proper_ae W s hn)).symm.trans
      (revisedCoreWrapped_pathLaw W s hn.le).map_eq⟩

/-- Resolvent columns are transported with the source and target sites.
This equality is pointwise even at singular matrices. -/
theorem revisedCoreWrapped_column [NeZero L] (s : Fin L) (hn : n ≤ L) (i : Site W n)
    (w : ℂ) (X : BandMatrix W L) :
    let e := revisedCoreWrappedEmbedding W s hn
    let p := boxIntervalSiteEmbedding W 0 (show 0+n ≤ L by omega)
    let t := ringBlockRotation W s
    revisedCoreColumn X w (e i) ∘ e = revisedCoreColumn (X.submatrix t t) w (p i) ∘ p := by
  intro e p t
  rw [revisedCoreColumn,revisedCoreColumn,shiftedBandMatrix_submatrix_perm,Matrix.inv_submatrix_equiv]
  rfl

end NHBandPoisson
