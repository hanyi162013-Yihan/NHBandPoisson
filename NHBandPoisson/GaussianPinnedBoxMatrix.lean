module

public import NHBandPoisson.PinnedLeftFromRow
public import NHBandPoisson.IntervalGaussianRowMoment
public import NHBandPoisson.GaussianRowWeightStability

/-! Replace the pinned row by its conditional Gaussian draw, preserving
the minor and the right pinned vector. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def gaussianPinnedBoxRowValue (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : BoxRowColumns P a → ℂ) (j : Site W ℓ) : ℂ :=
  if h : P (a,j) then gaussianPinnedBoxRow P A z a ξ ⟨j,h⟩ else 0

noncomputable def gaussianPinnedBoxMatrix (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : BoxRowColumns P a → ℂ) : BandMatrix W ℓ :=
  A.updateRow a (gaussianPinnedBoxRowValue P A z a ξ)

theorem measurable_gaussianPinnedBoxRowValue (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (a j : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × (BoxRowColumns P a → ℂ) ↦
      gaussianPinnedBoxRowValue P p.1 z a p.2 j) := by
  by_cases h : P (a,j)
  · simp only [gaussianPinnedBoxRowValue,dite_eq_left h]
    exact measurable_gaussianPinnedBoxRow_apply P z a ⟨j,h⟩
  · simp only [gaussianPinnedBoxRowValue,dite_eq_right h]
    exact measurable_const

theorem measurable_gaussianPinnedBoxMatrix (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (a : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × (BoxRowColumns P a → ℂ) ↦ gaussianPinnedBoxMatrix P p.1 z a p.2) := by
  apply Measurable.of_eval_matrix
  intro i j
  by_cases hi : i=a
  · subst i
    simp only [gaussianPinnedBoxMatrix,Matrix.updateRow_self]
    exact measurable_gaussianPinnedBoxRowValue P z a j
  · simp only [gaussianPinnedBoxMatrix,Matrix.updateRow_ne hi]
    exact measurable_fst.eval_matrix (i := i) (j := j)

theorem gaussianPinnedBoxMatrix_eq_addGaussianRow (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : BoxRowColumns P a → ℂ) :
    gaussianPinnedBoxMatrix P A z a ξ =
      addGaussianRow (A.updateRow a 0) a (Function.Embedding.subtype fun j ↦ P (a,j))
        (gaussianPinnedBoxRow P A z a ξ) := by
  classical
  let E := Function.Embedding.subtype (fun j ↦ P (a,j))
  let F := gaussianPinnedBoxRow P A z a ξ
  ext i j
  by_cases hi : i=a
  · subst i
    unfold gaussianPinnedBoxMatrix addGaussianRow
    simp only [Matrix.updateRow_self,Matrix.add_apply,Matrix.sum_apply,Pi.zero_apply,zero_add]
    by_cases h : P (a,j)
    · rw [gaussianPinnedBoxRowValue,dite_eq_left h]
      let k : BoxRowColumns P a := ⟨j,h⟩
      rw [Finset.sum_eq_single k]
      · rw [show (Function.Embedding.subtype (fun k ↦ P (a,k))) k=j from rfl,Matrix.single_apply_same]
      · intro u _ hu
        apply Matrix.single_apply_of_col_ne
        exact fun he ↦ hu (Subtype.ext he)
      · exact fun hn ↦ (hn (Finset.mem_univ _)).elim
    · rw [gaussianPinnedBoxRowValue,dite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro u _
      apply Matrix.single_apply_of_col_ne
      exact fun he ↦ h (he ▸ u.property)
  · change (A.updateRow a (gaussianPinnedBoxRowValue P A z a ξ)) i j =
      addGaussianRow (A.updateRow a 0) a E F i j
    rw [addGaussianRow_off_pin _ _ _ _ hi,Matrix.updateRow_ne hi,Matrix.updateRow_ne hi]

theorem pinnedRowCandidate_gaussianPinnedBoxMatrix (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ξ : BoxRowColumns P a → ℂ) :
    pinnedRowCandidate (gaussianPinnedBoxMatrix P A z a ξ) z a=pinnedRowCandidate A z a :=
  pinnedRowCandidate_eq_of_exterior_eq z a fun j hj k ↦ by
    rw [gaussianPinnedBoxMatrix,Matrix.updateRow_ne hj]

theorem pinnedLeftFromRow_gaussianPinnedBoxMatrix (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a j : Site W ℓ) (ξ : BoxRowColumns P a → ℂ) :
    pinnedLeftFromRow A z a (gaussianPinnedBoxRowValue P A z a ξ) j =
      pinnedRowCandidate (gaussianPinnedBoxMatrix P A z a ξ)ᵀ z a j :=
  pinnedLeftFromRow_eq_transpose_candidate A z a j (gaussianPinnedBoxRowValue P A z a ξ)

theorem pinnedRowResidual_gaussianPinnedBoxMatrix (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (ha : P (a,a)) (ξ : BoxRowColumns P a → ℂ) :
    pinnedRowResidual (gaussianPinnedBoxMatrix P A z a ξ) z a=0 := by
  let F (j : BoxRowColumns P a) := pinnedRowCandidate A z a j.val
  have hNorm : 0<∑ j, ‖F j‖^2 := by
    have h := one_le_gaussianRowNorm_of_pin F ⟨a,ha⟩ (pinnedRowCandidate_at_pin A z a)
    rw [← gaussianRowNorm_sq]
    positivity
  have hAction : gaussianRowAction F (gaussianRowAtAction F z ξ)=z := by
    rw [gaussianRowAtAction,gaussianRowAction_add,gaussianRowAction_residual F ξ hNorm,
      gaussianRowAction_lift F z hNorm,zero_add]
  rw [gaussianPinnedBoxMatrix_eq_addGaussianRow,pinnedRowResidual_addGaussianRow]
  have hPin : pinnedRowCandidate (A.updateRow a 0) z a=pinnedRowCandidate A z a :=
    pinnedRowCandidate_eq_of_exterior_eq z a fun j hj k ↦ by rw [Matrix.updateRow_ne hj]
  rw [hPin]
  change gaussianRowAction F (gaussianRowAtAction F z ξ)+pinnedRowResidual (A.updateRow a 0) z a=0
  rw [hAction,pinnedRowResidual_eq_action_sub,hPin]
  simp [Matrix.mulVec,dotProduct,Matrix.updateRow_self]

end NHBandPoisson
