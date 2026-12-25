module

public import NHBandPoisson.JointSquareBranchArea
public import NHBandPoisson.JointOpenSitePivots
public import NHBandPoisson.OpenKernelRetainedRows
public import NHBandPoisson.GaussianPinnedSpectralRegularity

/-! Apply the square-chart branch area formula to the actual independent
Gaussian entries of the ordinary open path. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev OpenJointScalarCount (W ℓ : ℕ) := ℓ*W-1

def openJointScalarSupport (hW : 0<W) (hℓ : 0<ℓ)
    (i j : Fin (OpenJointScalarCount W ℓ+1)) : Prop :=
  OpenAdjacent (openJointScalarSiteEquiv W ℓ hW hℓ i).1 (openJointScalarSiteEquiv W ℓ hW hℓ j).1

instance (hW : 0<W) (hℓ : 0<ℓ) : DecidableRel (openJointScalarSupport hW hℓ) := fun i j ↦
  inferInstanceAs (Decidable (OpenAdjacent (openJointScalarSiteEquiv W ℓ hW hℓ i).1
    (openJointScalarSiteEquiv W ℓ hW hℓ j).1))

theorem openJointScalarSupport_pivots (hW : 0<W) (hℓ : 0<ℓ) :
    ∀ i j, JointScalarPivot i j → openJointScalarSupport hW hℓ i j := by
  intro i j h
  rcases h with h | h
  · subst j
    exact Or.inl rfl
  · let e : Fin (OpenJointScalarCount W ℓ) := ⟨i.val,by have := j.isLt; omega⟩
    have hi : e.castSucc=i := Fin.ext rfl
    have hj : e.succ=j := Fin.ext h
    rw [← hi,← hj]
    exact openAdjacent_openJointScalarSiteEquiv_succ W ℓ hW hℓ e

def openJointScalarEntryEquiv (hW : 0<W) (hℓ : 0<ℓ) :
    JointSupportedEntry (openJointScalarSupport hW hℓ) ≃ OpenDirectedEntry W ℓ where
  toFun p := ⟨(openJointScalarSiteEquiv W ℓ hW hℓ p.val.1,
    openJointScalarSiteEquiv W ℓ hW hℓ p.val.2),p.property⟩
  invFun p := ⟨((openJointScalarSiteEquiv W ℓ hW hℓ).symm p.val.1,
    (openJointScalarSiteEquiv W ℓ hW hℓ).symm p.val.2),by simpa [openJointScalarSupport] using p.property⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

noncomputable def openJointScalarEntries (hW : 0<W) (hℓ : 0<ℓ) :
    (OpenDirectedEntry W ℓ → ℂ) ≃ᵐ (JointSupportedEntry (openJointScalarSupport hW hℓ) → ℂ) :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (openJointScalarEntryEquiv hW hℓ).symm

theorem measurePreserving_openJointScalarEntries (hW : 0<W) (hℓ : 0<ℓ) :
    MeasurePreserving (openJointScalarEntries hW hℓ) (openSampleLaw W ℓ)
      (Measure.pi (fun _ : JointSupportedEntry (openJointScalarSupport hW hℓ) ↦ entryLaw W)) :=
  measurePreserving_piCongrLeft (fun _ ↦ entryLaw W) (openJointScalarEntryEquiv hW hℓ).symm

theorem jointMatrixOfEntries_openJointScalarEntries (hW : 0<W) (hℓ : 0<ℓ)
    (x : OpenDirectedEntry W ℓ → ℂ) :
    jointMatrixOfEntries (openJointScalarSupport hW hℓ) (openJointScalarEntries hW hℓ x)=
      (assembleOpen x).submatrix (openJointScalarSiteEquiv W ℓ hW hℓ) (openJointScalarSiteEquiv W ℓ hW hℓ) := by
  ext i j
  let S := openJointScalarSupport hW hℓ
  let e := openJointScalarSiteEquiv W ℓ hW hℓ
  change (if h : S i j then openJointScalarEntries hW hℓ x ⟨(i,j),h⟩ else 0)=
    (if h : OpenAdjacent (e i).1 (e j).1 then x ⟨(e i,e j),h⟩ else 0)
  by_cases h : S i j
  · have H : OpenAdjacent (e i).1 (e j).1 := h
    rw [dite_eq_left h,dite_eq_left H]
    exact piCongrLeft_complex_apply (openJointScalarEntryEquiv hW hℓ) x ⟨(i,j),h⟩
  · have H : ¬OpenAdjacent (e i).1 (e j).1 := h
    rw [dite_eq_right h,dite_eq_right H]

theorem ae_openJointLabeledCofactorsNonzero (hW : 0<W) (hℓ : 0<ℓ)
    (j : JointSpectralLabel (OpenJointScalarCount W ℓ)) :
    ∀ᵐ v ∂Measure.pi (fun _ : JointSupportedEntry (openJointScalarSupport hW hℓ) ↦ entryLaw W),
      JointLabeledCofactorsNonzero (openJointScalarSupport hW hℓ) j v := by
  let E := openJointScalarEntries hW hℓ
  let S := openJointScalarSupport hW hℓ
  let e := openJointScalarSiteEquiv W ℓ hW hℓ
  rw [← (measurePreserving_openJointScalarEntries hW hℓ).map_eq]
  apply (ae_map_iff E.measurable.aemeasurable (measurableSet_jointLabeledCofactorsNonzero S j)).mpr
  have hC := ae_openCharpoly_coprime_principalMinors (ℓ:=ℓ) hW
  have hM : ∀ᵐ x ∂openSampleLaw W ℓ, ∀ i, IsCoprime (assembleOpen x).charpoly
      (principalMinor (assembleOpen x) i).charpoly := by
    rw [show openMatrixLaw W ℓ=(openSampleLaw W ℓ).map assembleOpen from rfl] at hC
    exact ae_of_ae_map (continuous_assembleOpen W ℓ).measurable.aemeasurable hC
  filter_upwards [hM] with x hX
  let A := assembleOpen x
  let z := jointLabeledEigenvalue S j (E x)
  have hA : jointMatrixOfEntries S (E x)=A.submatrix e e := jointMatrixOfEntries_openJointScalarEntries hW hℓ x
  have hRoot : A.charpoly.IsRoot z := by
    have hChar : (A.submatrix e e).charpoly=A.charpoly := Matrix.charpoly_reindex e.symm A
    have he : (jointMatrixOfEntries S (E x)).charpoly=A.charpoly := by rw [hA,hChar]
    have h : (jointMatrixOfEntries S (E x)).charpoly.IsRoot z :=
      orderedEigenvalues_isRoot (jointMatrixOfEntries S (E x)) j
    rwa [he] at h
  have hShift : jointLabeledShift S j (E x)=(shiftedBandMatrix A z).submatrix e e := by
    rw [jointLabeledShift,hA]
    ext i k
    by_cases h : i=k
    · subst k
      simp [shiftedBandMatrix,Matrix.one_apply,z]
    · have he : e i≠e k := fun he ↦ h (e.injective he)
      simp [shiftedBandMatrix,Matrix.one_apply,h,he,Matrix.submatrix_apply,z]
  intro i
  rw [hShift,Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply,adjugate_diag_eq_principalMinor_det]
  apply (eval_principalMinor_charpoly_ne_zero_iff A (e i) z).mp
  have h := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mp (hX (e i)) z
  exact h.resolve_left (fun hn ↦ hn (Polynomial.IsRoot.def.mp hRoot))

end NHBandPoisson
