module

public import NHBandPoisson.OpenKernelDiagonalSplit
public import NHBandPoisson.DependentRowProduct
public import NHBandPoisson.GaussianPinnedRowSplit

/-! Group the independent open-chain entries by retained and omitted rows. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev OpenKernelActive (r : Site W ℓ) := {j : Site W ℓ // OpenAdjacent r.1 j.1}

def openKernelDiagonalLabel (r : Site W ℓ) : OpenKernelActive r := ⟨r,Or.inl rfl⟩

abbrev OpenKernelOffColumn (r : Site W ℓ) := RowOffPin (openKernelDiagonalLabel r)

abbrev OpenKernelOffRows (i : Site W ℓ) := ∀ r : DeletedSite i, OpenKernelOffColumn r.val → ℂ

abbrev OpenKernelRetainedRows (i : Site W ℓ) := ∀ r : DeletedSite i, OpenKernelActive r.val → ℂ

def openKernelOtherIndexEquiv (i : Site W ℓ) :
    ((Σ r : DeletedSite i, OpenKernelOffColumn r.val) ⊕ OpenKernelActive i) ≃ OpenKernelOtherEntry i where
  toFun
    | Sum.inl ⟨r,j⟩ => ⟨⟨(r.val,j.val.val),j.val.property⟩, fun h ↦
        j.property (Subtype.ext h.1.symm)⟩
    | Sum.inr j => ⟨⟨(i,j.val),j.property⟩, fun h ↦ h.2 rfl⟩
  invFun p := if h : p.val.val.1 = i then
      Sum.inr ⟨p.val.val.2, by simpa only [h] using p.val.property⟩
    else Sum.inl ⟨⟨p.val.val.1,h⟩,⟨⟨p.val.val.2,p.val.property⟩, fun he ↦
      p.property ⟨(congrArg Subtype.val he).symm,h⟩⟩⟩
  left_inv p := by
    rcases p with ⟨r,j⟩ | j
    · simp only [dite_eq_right r.property]
    · simp
  right_inv p := by
    by_cases hp : p.val.val.1 = i
    · simp only [dite_eq_left hp]
      exact Subtype.ext (Subtype.ext (Prod.ext hp.symm rfl))
    · simp only [dite_eq_right hp]

/-- Split the remaining entries into the off-diagonal part of each
retained row and the complete omitted row. -/
noncomputable def splitOpenKernelRows (i : Site W ℓ) :
    (OpenKernelOtherEntry i → ℂ) ≃ᵐ OpenKernelOffRows i × (OpenKernelActive i → ℂ) :=
  let I := (Σ r : DeletedSite i, OpenKernelOffColumn r.val) ⊕ OpenKernelActive i
  let e := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) (openKernelOtherIndexEquiv i).symm
  let t := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ↦ ℂ)
  let c := MeasurableEquiv.piCurry (fun (r : DeletedSite i) (_ : OpenKernelOffColumn r.val) ↦ ℂ)
  e.trans (t.trans (c.prodCongr (MeasurableEquiv.refl _)))

theorem splitOpenKernelRows_map (i : Site W ℓ) :
    (Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W)).map (splitOpenKernelRows i) =
      (Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelOffColumn r.val ↦ entryLaw W))).prod
        (Measure.pi (fun _ : OpenKernelActive i ↦ entryLaw W)) := by
  let S := Σ r : DeletedSite i, OpenKernelOffColumn r.val
  let T := OpenKernelActive i
  let I := S ⊕ T
  let e := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) (openKernelOtherIndexEquiv i).symm
  let t := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ↦ ℂ)
  let c := MeasurableEquiv.piCurry (fun (r : DeletedSite i) (_ : OpenKernelOffColumn r.val) ↦ ℂ)
  have he := measurePreserving_piCongrLeft (fun _ : I ↦ entryLaw W) (openKernelOtherIndexEquiv i).symm
  have ht := measurePreserving_sumPiEquivProdPi (fun _ : I ↦ entryLaw W)
  have hc := measurePreserving_piCurry (fun (r : DeletedSite i) (_ : OpenKernelOffColumn r.val) ↦ entryLaw W)
  have hid := MeasurePreserving.id (Measure.pi (fun _ : T ↦ entryLaw W))
  exact ((hc.prod hid).comp (ht.comp he)).map_eq

theorem piCongrLeft_complex_apply {I J : Type*} (e : I ≃ J) (x : J → ℂ) (i : I) :
    MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) e.symm x i = x (e i) := by
  calc
    _ = MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) e.symm x (e.symm (e i)) :=
      congrArg _ (e.symm_apply_apply i).symm
    _ = _ := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : I ↦ ℂ) x (e i)

theorem splitOpenKernelRows_off_apply (i : Site W ℓ) (b : OpenKernelOtherEntry i → ℂ)
    (r : DeletedSite i) (j : OpenKernelOffColumn r.val) :
    (splitOpenKernelRows i b).1 r j = b (openKernelOtherIndexEquiv i (Sum.inl ⟨r,j⟩)) :=
  piCongrLeft_complex_apply (openKernelOtherIndexEquiv i) b (Sum.inl ⟨r,j⟩)

theorem splitOpenKernelRows_omitted_apply (i : Site W ℓ) (b : OpenKernelOtherEntry i → ℂ)
    (j : OpenKernelActive i) :
    (splitOpenKernelRows i b).2 j = b (openKernelOtherIndexEquiv i (Sum.inr j)) :=
  piCongrLeft_complex_apply (openKernelOtherIndexEquiv i) b (Sum.inr j)

/-- Assemble full retained and omitted rows on the ordinary open support. -/
def assembleOpenKernelRows (i : Site W ℓ)
    (x : OpenKernelRetainedRows i) (y : OpenKernelActive i → ℂ) : BandMatrix W ℓ :=
  fun r j ↦ if h : OpenAdjacent r.1 j.1 then
    if h' : r = i then y ⟨j,h' ▸ h⟩ else x ⟨r,h'⟩ ⟨j,h⟩
  else 0

theorem continuous_assembleOpenKernelRows (i : Site W ℓ) :
    Continuous (fun p : OpenKernelRetainedRows i × (OpenKernelActive i → ℂ) ↦
      assembleOpenKernelRows i p.1 p.2) := by
  apply continuous_matrix
  intro r j
  by_cases h : OpenAdjacent r.1 j.1
  · by_cases h' : r = i
    · subst r
      have he : (fun p : OpenKernelRetainedRows i × (OpenKernelActive i → ℂ) ↦
          assembleOpenKernelRows i p.1 p.2 i j) = fun p ↦ p.2 ⟨j,h⟩ := by
        funext p
        simp [assembleOpenKernelRows, h]
      rw [he]
      exact (continuous_apply (⟨j,h⟩ : OpenKernelActive i)).comp continuous_snd
    · have hm : Continuous (fun x : OpenKernelRetainedRows i ↦ x ⟨r,h'⟩) :=
        continuous_apply (⟨r,h'⟩ : DeletedSite i)
      have hc : Continuous (fun x : OpenKernelRetainedRows i ↦ x ⟨r,h'⟩ ⟨j,h⟩) :=
        (continuous_apply (⟨j,h⟩ : OpenKernelActive r)).comp hm
      simpa only [assembleOpenKernelRows, dite_eq_left h, dite_eq_right h', Function.comp_def] using
        hc.comp continuous_fst
  · simpa only [assembleOpenKernelRows, dite_eq_right h] using (continuous_const (y := (0 : ℂ)))

theorem assembleOpenKernelRows_insertPinnedRow (i : Site W ℓ)
    (d : DeletedSite i → ℂ) (b : OpenKernelOtherEntry i → ℂ) :
    assembleOpenKernelRows i
      (fun r ↦ insertPinnedRow (openKernelDiagonalLabel r.val) ((splitOpenKernelRows i b).1 r,d r))
      (splitOpenKernelRows i b).2 = assembleOpenKernelSplit i (d,b) := by
  ext r j
  by_cases hr : r = i
  · subst r
    by_cases h : OpenAdjacent i.1 j.1
    · have hn : ¬IsRetainedOpenDiagonal i ⟨(i,j),h⟩ := fun he ↦ he.2 rfl
      rw [assembleOpenKernelRows, dite_eq_left h, dite_eq_left rfl, splitOpenKernelRows_omitted_apply]
      by_cases hj : i = j
      · subst j
        simp [assembleOpenKernelSplit, assembleOpenKernelOther, h, hn]
        rfl
      · simp [assembleOpenKernelSplit, assembleOpenKernelOther, h, hn, Matrix.diagonal_apply_ne _ hj]
        rfl
    · have hn : i ≠ j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
      simp [assembleOpenKernelRows, assembleOpenKernelSplit, assembleOpenKernelOther, h,
        Matrix.diagonal_apply_ne _ hn]
  · by_cases h : OpenAdjacent r.1 j.1
    · rw [assembleOpenKernelRows, dite_eq_left h, dite_eq_right hr]
      by_cases hj : r = j
      · subst j
        have hd : IsRetainedOpenDiagonal i ⟨(r,r),h⟩ := ⟨rfl,hr⟩
        have hs : (⟨r,h⟩ : OpenKernelActive r) = openKernelDiagonalLabel r := Subtype.ext rfl
        simp [insertPinnedRow, hs, assembleOpenKernelSplit, assembleOpenKernelOther, h, hd, extendAtZero,hr]
      · have hn : ¬IsRetainedOpenDiagonal i ⟨(r,j),h⟩ := fun he ↦ hj he.1
        have hne : (⟨j,h⟩ : OpenKernelActive r) ≠ openKernelDiagonalLabel r :=
          fun he ↦ hj (congrArg Subtype.val he).symm
        rw [insertPinnedRow, dite_eq_left hne]
        change (splitOpenKernelRows i b).1 ⟨r,hr⟩ ⟨⟨j,h⟩,hne⟩ = _
        rw [splitOpenKernelRows_off_apply]
        simp [assembleOpenKernelSplit, assembleOpenKernelOther, h, hn, Matrix.diagonal_apply_ne _ hj]
        rfl
    · have hn : r ≠ j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
      simp [assembleOpenKernelRows, assembleOpenKernelSplit, assembleOpenKernelOther, h,
        Matrix.diagonal_apply_ne _ hn]

end NHBandPoisson
