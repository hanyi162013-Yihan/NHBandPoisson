module

public import NHBandPoisson.OpenProjectiveIntensity
public import NHBandPoisson.OpenKernelRowMoments
public import NHBandPoisson.ProductGaussianSlices

/-! Sample the all-row projective constraint on an open path using
independent Gaussian row regressions. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def openProjectiveRowCoefficients (v : BandVector W ℓ) (r : Site W ℓ)
    (j : OpenKernelActive r) : ℂ :=
  v j.val/v r

abbrev OpenProjectiveOffRows (W ℓ : ℕ) := ∀ r : Site W ℓ, RowOffPin (openKernelDiagonalLabel r) → ℂ

def openProjectiveOffSiteEquiv (r : Site W ℓ) :
    RowOffPin (openKernelDiagonalLabel r) ≃ {j : Site W ℓ // OpenAdjacent r.1 j.1 ∧ r≠j} where
  toFun p := ⟨p.val.val,p.val.property,fun h ↦ p.property (Subtype.ext h.symm)⟩
  invFun p := ⟨⟨p.val,p.property.1⟩,fun h ↦ p.property.2 (congrArg Subtype.val h).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def openProjectiveOffEntryEmbedding (W ℓ : ℕ) :
    (Σ r : Site W ℓ, RowOffPin (openKernelDiagonalLabel r)) ↪ OffDiagonalEntry W ℓ where
  toFun p :=
    let j := openProjectiveOffSiteEquiv p.1 p.2
    ⟨⟨(p.1,j.val),openAdjacent_adjacent j.property.1⟩,j.property.2⟩
  inj' := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    have hR : r=s := congrArg (fun p : OffDiagonalEntry W ℓ ↦ p.val.val.1) h
    subst s
    have hC := congrArg (fun p : OffDiagonalEntry W ℓ ↦ p.val.val.2) h
    have hJ : j=k := (openProjectiveOffSiteEquiv r).injective (Subtype.ext hC)
    subst k
    rfl

def openProjectiveOffRowsOfSample (b : OffDiagonalEntry W ℓ → ℂ) : OpenProjectiveOffRows W ℓ :=
  fun r j ↦ b (openProjectiveOffEntryEmbedding W ℓ ⟨r,j⟩)

theorem measurePreserving_openProjectiveOffRowsOfSample :
    MeasurePreserving (openProjectiveOffRowsOfSample (W:=W) (ℓ:=ℓ)) (offDiagonalLaw W ℓ)
      (Measure.pi (fun r : Site W ℓ ↦ Measure.pi
        (fun _ : RowOffPin (openKernelDiagonalLabel r) ↦ entryLaw W))) :=
  (measurePreserving_piCurry (fun (r : Site W ℓ) (_ : RowOffPin (openKernelDiagonalLabel r)) ↦ entryLaw W)).comp
    (measurePreserving_pi_restrict_embedding (openProjectiveOffEntryEmbedding W ℓ) (entryLaw W))

theorem openProjectiveRowCoefficients_diag (v : BandVector W ℓ) (r : Site W ℓ) (hv : v r≠0) :
    openProjectiveRowCoefficients v r (openKernelDiagonalLabel r)=1 := div_self hv

theorem pinnedDiagonal_eq_openProjectiveSolvedDiagonal
    (i : Site W ℓ) (x : BandVector W ℓ) (b : OffDiagonalEntry W ℓ → ℂ) (r : Site W ℓ) :
    pinnedDiagonal (assembleOpenOffDiagonal b) i x r=x i-
      gaussianOffPinAction (openProjectiveRowCoefficients (pinnedVector i x) r)
        (openKernelDiagonalLabel r) (openProjectiveOffRowsOfSample b r) := by
  let v := pinnedVector i x
  let q := openProjectiveOffRowsOfSample b
  let E := openProjectiveOffSiteEquiv r
  let O := assembleOpenOffDiagonal b
  have h (j : {j : Site W ℓ // OpenAdjacent r.1 j.1 ∧ r≠j}) :
      O r j.val=b ⟨⟨(r,j.val),openAdjacent_adjacent j.property.1⟩,j.property.2⟩ := by
    unfold O assembleOpenOffDiagonal cutPeriodicWrap assembleOffDiagonal
    rw [ite_eq_left j.property.1,dite_eq_left (openAdjacent_adjacent j.property.1),dite_eq_left j.property.2]
  have hSum : (O *ᵥ v) r=∑ j : RowOffPin (openKernelDiagonalLabel r), q r j*v j.val.val := by
    rw [Matrix.mulVec,dotProduct]
    let g (j : Site W ℓ) := O r j*v j
    calc
      _ = ∑ j : Site W ℓ, if OpenAdjacent r.1 j.1 ∧ r≠j then g j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases ha : OpenAdjacent r.1 j.1
        · by_cases hr : r=j
          · subst j
            simp [g,O,assembleOpenOffDiagonal,cutPeriodicWrap,assembleOffDiagonal]
          · rw [ite_eq_left ⟨ha,hr⟩]
        · simp [g,O,assembleOpenOffDiagonal,cutPeriodicWrap,ha]
      _ = ∑ j : {j : Site W ℓ // OpenAdjacent r.1 j.1 ∧ r≠j}, g j.val := by
        rw [← Finset.sum_filter]
        symm
        simpa only [Finset.subtype_univ] using
          (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun j : Site W ℓ ↦ OpenAdjacent r.1 j.1 ∧ r≠j) g)
      _ = _ := by
        rw [← E.sum_comp (fun j ↦ g j.val)]
        apply Finset.sum_congr rfl
        intro j _
        unfold g
        rw [h]
        rfl
  unfold pinnedDiagonal
  rw [hSum]
  congr 1
  unfold gaussianOffPinAction openProjectiveRowCoefficients
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change q r j*v j.val.val/v r=(v j.val.val/v r)*q r j
  ring

theorem pinnedMatrix_eq_openProjectiveSolvedRows
    (i : Site W ℓ) (x : BandVector W ℓ) (b : OffDiagonalEntry W ℓ → ℂ) :
    pinnedMatrix (assembleOpenOffDiagonal b) i x=
      assembleOpenKernelRowsFull (fun r ↦ solvedGaussianRow
        (openProjectiveRowCoefficients (pinnedVector i x) r) (openKernelDiagonalLabel r)
        (x i) (openProjectiveOffRowsOfSample b r)) := by
  apply Matrix.ext
  intro r j
  by_cases h : OpenAdjacent r.1 j.1
  · rw [assembleOpenKernelRowsFull,dite_eq_left h]
    by_cases hr : r=j
    · subst j
      simp only [pinnedMatrix,Matrix.add_apply,Matrix.diagonal_apply_eq,assembleOpenOffDiagonal,
        cutPeriodicWrap,ite_eq_left (show OpenAdjacent r.1 r.1 from Or.inl rfl),assembleOffDiagonal,
        dite_eq_left (show Adjacent r.1 r.1 from Or.inl rfl),dite_eq_right (show ¬r≠r from not_ne_iff.mpr rfl),zero_add]
      change pinnedDiagonal (assembleOpenOffDiagonal b) i x r=
        solvedGaussianRow (openProjectiveRowCoefficients (pinnedVector i x) r) (openKernelDiagonalLabel r)
          (x i) (openProjectiveOffRowsOfSample b r) (openKernelDiagonalLabel r)
      rw [pinnedDiagonal_eq_openProjectiveSolvedDiagonal,solvedGaussianRow,insertPinnedRow,dite_eq_right (not_ne_iff.mpr rfl)]
    · rw [pinnedMatrix,Matrix.add_apply,Matrix.diagonal_apply_ne _ hr,add_zero]
      have hj : (⟨j,h⟩ : OpenKernelActive r)≠openKernelDiagonalLabel r :=
        fun he ↦ hr (congrArg Subtype.val he).symm
      simp only [assembleOpenOffDiagonal,cutPeriodicWrap,ite_eq_left h,assembleOffDiagonal,
        dite_eq_left (openAdjacent_adjacent h),dite_eq_left hr,solvedGaussianRow,insertPinnedRow,dite_eq_left hj]
      rfl
  · rw [assembleOpenKernelRowsFull,dite_eq_right h]
    have hr : r≠j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
    simp [pinnedMatrix,assembleOpenOffDiagonal,cutPeriodicWrap,h,Matrix.diagonal_apply_ne _ hr]

end NHBandPoisson
