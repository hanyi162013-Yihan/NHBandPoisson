module

public import NHBandPoisson.OpenSchurDiagonalVariables
public import NHBandPoisson.IndependentEntryGroups
public import NHBandPoisson.EntryMarginals

/-! Almost-sure nonsingularity under independent Gaussian additions to
the diagonal blocks, with all joining blocks fixed. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {w W n : ℕ}

abbrev GaussianDiagonalEntry (W n : ℕ) :=
  Σ _ : Fin n, SupportedBoxEntry (fullBoxSupport W 1)

def assembleGaussianDiagonal {W n : ℕ} (x : GaussianDiagonalEntry W n → ℂ) : Fin n → BandMatrix W 1 :=
  fun b ↦ assembleDenseBox (fun j ↦ x ⟨b,j⟩)

theorem measurePreserving_assembleGaussianDiagonal (w W n : ℕ) :
    MeasurePreserving (assembleGaussianDiagonal (W := W) (n := n))
      (Measure.pi (fun _ : GaussianDiagonalEntry W n ↦ entryLaw w))
      (Measure.pi (fun _ : Fin n ↦ denseBoxLaw w W 1)) := by
  have hG := measurePreserving_entryGroups (Equiv.refl (GaussianDiagonalEntry W n)) (entryLaw w)
  have hD : MeasurePreserving (assembleDenseBox (d := W) (ℓ := 1))
      (Measure.pi (fun _ : SupportedBoxEntry (fullBoxSupport W 1) ↦ entryLaw w))
      (denseBoxLaw w W 1) := ⟨(continuous_assembleDenseBox W 1).measurable,rfl⟩
  exact (measurePreserving_pi _ _ (fun _ : Fin n ↦ hD)).comp hG

theorem measurable_openAddDiagonal (A : BandMatrix W n) : Measurable (openAddDiagonal A) := by
  apply Measurable.of_eval_matrix
  intro i j
  unfold openAddDiagonal
  simp only [Matrix.add_apply,diagonalBlockMatrix,Matrix.of_apply]
  by_cases h : i.1=j.1
  · simpa only [ite_eq_left h,extractBlock,Matrix.of_apply] using
      ((measurable_pi_apply i.1).eval_matrix (i := (0,i.2)) (j := (0,j.2))).const_add (A i j)
  · simpa only [ite_eq_right h,add_zero] using (measurable_const (a := A i j) :
      Measurable (fun _ : Fin n → BandMatrix W 1 ↦ A i j))

theorem ae_openAddDiagonal_det_ne_zero (hw : 0<w) (A : BandMatrix W n) :
    ∀ᵐ Y ∂Measure.pi (fun _ : Fin n ↦ denseBoxLaw w W 1), (openAddDiagonal A Y).det≠0 := by
  let E := GaussianDiagonalEntry W n
  let : NullSingletonClass (entryLaw w) := entryLaw_nullSingletonClass hw
  let S : Matrix (Site W n) (Site W n) (MvPolynomial E ℂ) := fun i j ↦
    MvPolynomial.C (A i j) + if i.1=j.1 then
      MvPolynomial.X ⟨i.1,⟨((0,i.2),(0,j.2)),trivial⟩⟩ else 0
  let p := S.det
  have hEval (x : E → ℂ) : MvPolynomial.eval x p = (openAddDiagonal A (assembleGaussianDiagonal x)).det := by
    unfold p
    rw [RingHom.map_det]
    congr 1
    ext i j
    change MvPolynomial.eval x (S i j)=_
    by_cases h : i.1=j.1 <;> simp [S,openAddDiagonal,assembleGaussianDiagonal,assembleDenseBox,
      diagonalBlockMatrix,extractBlock,h]
  obtain ⟨t,ht⟩ := (Polynomial.eventually_eval_ne_zero_cofinite
    (Matrix.charpoly_monic (-A)).ne_zero).exists
  have ht' : (A+Matrix.scalar (Site W n) t).det≠0 := by
    rw [Matrix.eval_charpoly,sub_neg_eq_add,add_comm] at ht
    exact ht
  let x (e : E) := if e.2.val.1=e.2.val.2 then t else 0
  have hOne : openAddDiagonal A (assembleGaussianDiagonal x)=A+Matrix.scalar (Site W n) t := by
    ext i j
    simp only [openAddDiagonal,Matrix.add_apply]
    congr 1
    by_cases h : i.1=j.1
    · have hEq : i=j ↔ i.2=j.2 := ⟨fun hij ↦ congrArg Prod.snd hij,Prod.ext h⟩
      simp [diagonalBlockMatrix,assembleGaussianDiagonal,assembleDenseBox,extractBlock,x,h,
        Matrix.scalar,Matrix.diagonal_apply,hEq]
    · have hh : i≠j := fun he ↦ h (congrArg Prod.fst he)
      simp [diagonalBlockMatrix,h,Matrix.scalar,hh]
  have hp : p≠0 := by
    intro hp
    have h := hEval x
    rw [hOne,hp,map_zero] at h
    exact ht' h.symm
  have hM : MeasurableSet {Y : Fin n → BandMatrix W 1 | (openAddDiagonal A Y).det≠0} :=
    (measurableSet_singleton (0 : ℂ)).compl.preimage (continuous_id.matrix_det.measurable.comp (measurable_openAddDiagonal A))
  have hLaw := measurePreserving_assembleGaussianDiagonal w W n
  rw [← hLaw.map_eq]
  apply (ae_map_iff hLaw.measurable.aemeasurable hM).mpr
  filter_upwards [ae_eval_ne_zero_pi (entryLaw w) p hp] with y hy
  change MvPolynomial.eval y p≠0 at hy
  rwa [hEval] at hy

theorem measurableSet_openTailDetNonzero (W n : ℕ) :
    MeasurableSet {A : BandMatrix W (n+1) | openTailDetNonzero W n A} := by
  have hA (m : ℕ) : MeasurableSet {A : BandMatrix W (m+1) | A.det≠0} :=
    (measurableSet_singleton (0 : ℂ)).compl.preimage continuous_id.matrix_det.measurable
  induction n with
  | zero => exact hA 0
  | succ n ih =>
    exact (hA (n+1)).inter (ih.preimage (continuous_id.matrix_submatrix openTailSite openTailSite).measurable)

theorem ae_openAddDiagonal_tailDetNonzero (hw : 0<w) (A : BandMatrix W (n+1)) :
    ∀ᵐ Y ∂Measure.pi (fun _ : Fin (n+1) ↦ denseBoxLaw w W 1), openTailDetNonzero W n (openAddDiagonal A Y) := by
  induction n with
  | zero => exact ae_openAddDiagonal_det_ne_zero hw A
  | succ n ih =>
    let e : Fin (n+1) ↪ Fin (n+2) := ⟨Fin.succ,Fin.succ_injective _⟩
    have hTail := measurePreserving_pi_restrict_embedding e (denseBoxLaw w W 1)
    have hSet : MeasurableSet {Y : Fin (n+1) → BandMatrix W 1 |
        openTailDetNonzero W n (openAddDiagonal (openTailMatrix A) Y)} :=
      (measurableSet_openTailDetNonzero W n).preimage (measurable_openAddDiagonal (openTailMatrix A))
    have ht := ih (openTailMatrix A)
    rw [← hTail.map_eq] at ht
    have ht' := (ae_map_iff hTail.measurable.aemeasurable hSet).mp ht
    filter_upwards [ae_openAddDiagonal_det_ne_zero hw A,ht'] with y hd ht
    change (openAddDiagonal A y).det≠0 at hd
    change openTailDetNonzero W n (openAddDiagonal (openTailMatrix A) (fun b ↦ y b.succ)) at ht
    exact ⟨hd,by rwa [openTailMatrix_addDiagonal]⟩

end NHBandPoisson
