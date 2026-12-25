module

public import NHBandPoisson.RevisedCoreRefresh
public import NHBandPoisson.CofactorDeletion

/-! The intermediate open matrix has been shifted at the source end
but still has centered Gaussian rows at the opposite end. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ} {w : ℂ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

theorem revisedCore_other_end (hn : 2 ≤ n) (i : Site W n) (hi : revisedCoreEnd i.1) :
    ∃ a : Fin n, a ≠ i.1 ∧ ∀ j : Fin n, revisedCoreEnd j ↔ j = i.1 ∨ j = a := by
  refine ⟨i.1.rev,?_,?_⟩
  · simp only [Ne,Fin.ext_iff,Fin.val_rev]
    unfold revisedCoreEnd at hi
    omega
  · intro j
    simp only [revisedCoreEnd,Fin.ext_iff,Fin.val_rev]
    unfold revisedCoreEnd at hi
    omega

def revisedCorePartialShift (a : Fin n) (w : ℂ) (X : BandMatrix W n) :=
  directionRefresh a (shiftedBandMatrix X w,X)

theorem measurable_revisedCorePartialShift (a : Fin n) (w : ℂ) :
    Measurable (revisedCorePartialShift (W:=W) a w) :=
  (measurable_directionRefresh _).comp
    ((continuous_shiftedBandMatrix w).measurable.prodMk measurable_id)

theorem ae_revisedCorePartialShift (hW : 0 < W) (i : Site W n) (a : Fin n) (w : ℂ) :
    ∀ᵐ X ∂μ, let D := revisedCorePartialShift a w X
      D.det ≠ 0 ∧ DirectionSupported E i.1 D ∧ D⁻¹ (i.1,i.2) i ≠ 0 := by
  let d (j : Site W n) := if j.1 = a then 0 else -w
  let e : {j : Site W n // j≠i} ↪ Site W n := Function.Embedding.subtype _
  filter_upwards [ae_revisedCore_diagonal_det hW d E,ae_revisedCore_diagonal_det hW d e,
    ae_openMatrixLaw_supported W n] with X hdet hminor hs
  have he : revisedCorePartialShift a w X = X + diagonal d := by
    ext j k
    by_cases hj : j = k
    · subst k
      by_cases ha : j.1 = a <;>
        simp [revisedCorePartialShift,directionRefresh,shiftedBandMatrix,d,ha,sub_eq_add_neg]
    · simp [revisedCorePartialShift,directionRefresh,shiftedBandMatrix,hj]
  have hd : (X + diagonal d).det ≠ 0 := hdet
  dsimp only
  rw [he]
  refine ⟨hd,?_,?_⟩
  · intro y j hj
    have hn : E (i.1,y) ≠ j := fun h ↦ hj ⟨directionCenter i.1 y,h⟩
    rw [Matrix.add_apply,diagonal_apply_ne _ hn,add_zero]
    exact directionSupported_open hs i.1 y j hj
  · change (X + diagonal d)⁻¹ i i ≠ 0
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
      adjugate_diag_eq_det_delete]
    exact mul_ne_zero (inv_ne_zero hd) hminor

theorem revisedCore_first_refresh (i : Site W n) (a : Fin n) (ha : a ≠ i.1)
    (he : ∀ j : Fin n, revisedCoreEnd j ↔ j = i.1 ∨ j = a)
    (w : ℂ) (X Y : BandMatrix W n) :
    revisedCoreCompletion w (directionRefresh i.1 (X,Y)) =
      revisedCoreChange i.1 (revisedCorePartialShift a w X) 0 Y := by
  ext j k
  by_cases hj : j.1 = i.1
  · rw [revisedCoreCompletion_end _ _ _ ((he _).mpr (Or.inl hj))]
    simp [revisedCoreChange,directionRefresh,hj,shiftedBandMatrix]
  by_cases hj' : j.1 = a
  · rw [revisedCoreCompletion_end _ _ _ ((he _).mpr (Or.inr hj'))]
    simp [revisedCoreChange,directionRefresh,revisedCorePartialShift,hj',ha]
  rw [revisedCoreCompletion_interior _ _ _ (by simp [he,hj,hj'])]
  simp [revisedCoreChange,directionRefresh,revisedCorePartialShift,shiftedBandMatrix,hj,hj']

theorem revisedCore_first_shift (i : Site W n) (a : Fin n) (ha : a ≠ i.1)
    (w : ℂ) (X Y : BandMatrix W n) :
    revisedCorePartialShift a w (directionRefresh i.1 (X,Y)) =
      revisedCoreChange i.1 (revisedCorePartialShift a w X) w Y := by
  ext j k
  by_cases hj : j.1 = i.1
  · simp [revisedCoreChange,directionRefresh,revisedCorePartialShift,shiftedBandMatrix,hj,Ne.symm ha]
  · simp [revisedCoreChange,directionRefresh,revisedCorePartialShift,shiftedBandMatrix,hj]

theorem revisedCore_second_refresh (a : Fin n) (w : ℂ) (X Y : BandMatrix W n) :
    revisedCorePartialShift a w (directionRefresh a (X,Y)) =
      revisedCoreChange a (shiftedBandMatrix X w) 0 Y := by
  ext j k
  by_cases hj : j.1 = a <;>
    simp [revisedCoreChange,directionRefresh,revisedCorePartialShift,shiftedBandMatrix,hj]

theorem revisedCore_second_shift (a : Fin n) (w : ℂ) (X Y : BandMatrix W n) :
    shiftedBandMatrix (directionRefresh a (X,Y)) w =
      revisedCoreChange a (shiftedBandMatrix X w) w Y := by
  ext j k
  by_cases hj : j.1 = a <;> simp [revisedCoreChange,directionRefresh,shiftedBandMatrix,hj]

end NHBandPoisson
