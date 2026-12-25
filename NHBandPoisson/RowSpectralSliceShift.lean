module

public import NHBandPoisson.PointwiseSpectralKernelCanonical

/-! Translating the Gaussian source diagonals translates the output of
a pinned row by the same scalar matrix. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

def boxRowSliceDiagonalShift (P : BoxEntrySupport W ℓ) (i : Site W ℓ)
    (hPin : P (i,i)) (z : ℂ) : BoxRowSliceSample P i :=
  (fun e ↦ if e.val.val.1=e.val.val.2 then z else 0,Pi.single ⟨i,hPin⟩ z)

private theorem assembleBoxRowExterior_add_sliceShift (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hP : ∀ j,P (j,j)) (i : Site W ℓ) (z : ℂ) (p : BoxRowSliceSample P i) :
    assembleBoxRowExterior P i (p+boxRowSliceDiagonalShift P i (hP i) z).1+Matrix.single i i z=
      assembleBoxRowExterior P i p.1+z • 1 := by
  ext r s
  by_cases hr : r=i
  · subst r
    by_cases hs : i=s <;> simp [assembleBoxRowExterior,Matrix.single_apply,Matrix.one_apply,hs]
  · have hi : i≠r := Ne.symm hr
    by_cases he : r=s
    · subst s
      simp [assembleBoxRowExterior,boxRowSliceDiagonalShift,Matrix.single_apply,Matrix.one_apply,hP r,hr,hi]
    · simp [assembleBoxRowExterior,boxRowSliceDiagonalShift,Matrix.single_apply,Matrix.one_apply,hr,hi,he]

theorem pinnedRowCandidate_boxRowSlice_shift (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hP : ∀ j,P (j,j)) (i : Site W ℓ) (z : ℂ) (p : BoxRowSliceSample P i) :
    pinnedRowCandidate (assembleBoxRowExterior P i (p+boxRowSliceDiagonalShift P i (hP i) z).1) z i=
      pinnedRowCandidate (assembleBoxRowExterior P i p.1) 0 i := by
  let A := assembleBoxRowExterior P i p.1
  let B := assembleBoxRowExterior P i (p+boxRowSliceDiagonalShift P i (hP i) z).1
  have h : B+Matrix.single i i z=A+z • 1 := assembleBoxRowExterior_add_sliceShift P hP i z p
  have hEq : B+Matrix.single i i z-z • 1=A := by rw [h,add_sub_cancel_right]
  have hB : pinnedRowCandidate B z i=pinnedRowCandidate (shiftedBandMatrix B z) 0 i := by
    simp only [pinnedRowCandidate,shiftedBandMatrix,zero_smul,sub_zero]
  change pinnedRowCandidate B z i=pinnedRowCandidate A 0 i
  rw [hB]
  apply pinnedRowCandidate_eq_of_exterior_eq
  intro r hr s
  have he := congrFun (congrFun hEq r) s
  simpa only [shiftedBandMatrix,Matrix.sub_apply,Matrix.add_apply,Matrix.single_apply_of_row_ne hr.symm,
    add_zero] using he

private theorem gaussianRowAtAction_add_single {J : Type*} [Fintype J] [DecidableEq J]
    (a : J→ℂ) (j : J) (ha : a j=1) (z : ℂ) (x : J→ℂ) :
    gaussianRowAtAction a z (x+Pi.single j z)=gaussianRowAtAction a 0 x+Pi.single j z := by
  have hAct : gaussianRowAction a (Pi.single j z)=z := by
    simp [gaussianRowAction,Pi.single_apply,Finset.sum_ite_eq',ha]
  unfold gaussianRowAtAction gaussianRowResidual
  rw [gaussianRowAction_add,hAct]
  funext k
  simp only [gaussianRowLift,Pi.add_apply,Pi.sub_apply,mul_add,mul_zero,add_zero]
  ring

theorem boxRowSliceMatrix_sub_smul (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hP : ∀ j,P (j,j)) (i : Site W ℓ) (z : ℂ) (p : BoxRowSliceSample P i) :
    boxRowSliceMatrix P i z (p+boxRowSliceDiagonalShift P i (hP i) z)-z • 1=
      boxRowSliceMatrix P i 0 p := by
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  let j : BoxRowColumns P i := ⟨i,hP i⟩
  let q := p+boxRowSliceDiagonalShift P i (hP i) z
  let A := assembleBoxRowExterior P i p.1
  let B := assembleBoxRowExterior P i q.1
  let a (k : BoxRowColumns P i) := pinnedRowCandidate A 0 i (e k)
  let x := gaussianRowAtAction a 0 p.2
  have ha : a j=1 := pinnedRowCandidate_at_pin A 0 i
  have hF : gaussianPinnedBoxRow P B z i q.2=x+Pi.single j z := by
    unfold gaussianPinnedBoxRow
    rw [show pinnedRowCandidate B z i=pinnedRowCandidate A 0 i from pinnedRowCandidate_boxRowSlice_shift P hP i z p]
    exact gaussianRowAtAction_add_single a j ha z p.2
  have hZero : gaussianPinnedBoxRow P A 0 i p.2=x := rfl
  change addGaussianRow B i e (gaussianPinnedBoxRow P B z i q.2)-z • 1=
    addGaussianRow A i e (gaussianPinnedBoxRow P A 0 i p.2)
  rw [hF,hZero]
  have hS : (∑ k : BoxRowColumns P i,Matrix.single i (e k) (Pi.single j z k))=Matrix.single i i z := by
    rw [Finset.sum_eq_single j]
    · simp [e,j]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  have hA : B+Matrix.single i i z-z • 1=A := by
    rw [show B+Matrix.single i i z=A+z • 1 from assembleBoxRowExterior_add_sliceShift P hP i z p,
      add_sub_cancel_right]
  unfold addGaussianRow
  simp only [Pi.add_apply,Matrix.single_add,Finset.sum_add_distrib,hS]
  rw [← hA]
  abel

theorem boxRowSliceWeight_eq_of_shift (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hP : ∀ j,P (j,j)) (i : Site W ℓ) (z : ℂ) (p : BoxRowSliceSample P i) :
    boxRowSliceWeight P i z (p+boxRowSliceDiagonalShift P i (hP i) z).1=
      ENNReal.ofReal (Real.exp (-‖z‖^2/
        gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) (assembleBoxRowExterior P i p.1) 0 i
          (Function.Embedding.subtype (fun j ↦ P (i,j))))/Real.pi) := by
  unfold boxRowSliceWeight gaussianRowSpectralVariance
  dsimp only
  rw [pinnedRowCandidate_boxRowSlice_shift P hP i z p]

end NHBandPoisson
