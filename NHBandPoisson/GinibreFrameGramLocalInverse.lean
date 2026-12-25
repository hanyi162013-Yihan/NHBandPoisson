module

public import NHBandPoisson.GinibreFrameGramLastRow
public import NHBandPoisson.GinibreFrameSuccessiveShiftEnergy

/-! The triangular Gram chart admits a recursive inverse continuous at
the identity. Each step removes the last row using its Schur complement. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

def ginibreFrameCoordinatesOfGram : (k : ℕ) →
    HermitianMatrixCoordinates k → HermitianMatrixCoordinates k
  | 0, y => y
  | k+1, y =>
    let e := hermitianLastCoordinateSplitEquiv k
    let s := e y
    let C := hermitianMatrixOfCoordinates s.2.2
    let z := C⁻¹ *ᵥ s.2.1
    let r := s.1-(star z ⬝ᵥ C *ᵥ z).re
    e.symm (Real.log r,(z,ginibreFrameCoordinatesOfGram k s.2.2))

theorem ginibreFrameCoordinatesOfGram_leftInverse (k : ℕ) :
    Function.LeftInverse (ginibreFrameCoordinatesOfGram k) ginibreFrameGramCoordinates := by
  induction k with
  | zero =>
    intro x
    apply Prod.ext <;> (funext i; exact Fin.elim0 (by first | exact i | exact i.1))
  | succ k ih =>
    intro x
    obtain ⟨⟨a,z,y⟩,rfl⟩ := (hermitianLastCoordinateSplitEquiv k).symm.surjective x
    rw [ginibreFrameGramCoordinates_splitLast]
    unfold ginibreFrameCoordinatesOfGram ginibreHermitianBorderCoordinates
    simp only [MeasurableEquiv.apply_symm_apply]
    have h := posDef_ginibreFrameGramCoordinates y
    have hz : (hermitianMatrixOfCoordinates (ginibreFrameGramCoordinates y))⁻¹ *ᵥ
        (hermitianMatrixOfCoordinates (ginibreFrameGramCoordinates y) *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),
        Matrix.one_mulVec]
    rw [hz,add_sub_cancel_right,Real.log_exp,ih]

private def lastCoordinateSplitLinearEquiv (k : ℕ) :
    HermitianMatrixCoordinates (k+1) ≃ₗ[ℝ] ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) where
  toAddEquiv := hermitianLastCoordinateSplitAddEquiv k
  map_smul' a x := by
    change hermitianLastCoordinateSplitEquiv k (a • x) =
      a • hermitianLastCoordinateSplitEquiv k x
    simp only [hermitianLastCoordinateSplitEquiv_apply]
    rfl

private theorem continuous_lastCoordinateSplit (k : ℕ) :
    Continuous (hermitianLastCoordinateSplitEquiv k) :=
  (lastCoordinateSplitLinearEquiv k).toContinuousLinearEquiv.continuous

private theorem continuous_lastCoordinateSplit_symm (k : ℕ) :
    Continuous (hermitianLastCoordinateSplitEquiv k).symm :=
  (lastCoordinateSplitLinearEquiv k).toContinuousLinearEquiv.symm.continuous

private theorem lastCoordinateSplit_readout_one (k : ℕ) :
    hermitianLastCoordinateSplitEquiv k
      (hermitianMatrixReadout (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)) =
      (1,(0,hermitianMatrixReadout (1 : Matrix (Fin k) (Fin k) ℂ))) := by
  rw [hermitianLastCoordinateSplitEquiv_apply]
  apply Prod.ext
  · simp [hermitianMatrixReadout]
  · apply Prod.ext
    · funext i
      simp [hermitianMatrixReadout, hermitianLastUpperEntry, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
    · apply Prod.ext
      · funext i
        simp [hermitianMatrixReadout]
      · funext i
        simp [hermitianMatrixReadout, Matrix.one_apply_ne i.2.property.ne,
          Matrix.one_apply_ne (hermitianLeadingUpperEntry i).2.property.ne]

theorem ginibreFrameCoordinatesOfGram_readout_one (k : ℕ) :
    ginibreFrameCoordinatesOfGram k
      (hermitianMatrixReadout (1 : Matrix (Fin k) (Fin k) ℂ)) = 0 := by
  have h : ginibreFrameGramCoordinates (0 : HermitianMatrixCoordinates k) =
      hermitianMatrixReadout (1 : Matrix (Fin k) (Fin k) ℂ) := by
    cases k with
    | zero => exact Subsingleton.elim _ _
    | succ k => simp [ginibreFrameGramCoordinates]
  rw [← h,ginibreFrameCoordinatesOfGram_leftInverse]

theorem continuousAt_ginibreFrameCoordinatesOfGram_readout_one (k : ℕ) :
    ContinuousAt (ginibreFrameCoordinatesOfGram k)
      (hermitianMatrixReadout (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  induction k with
  | zero => exact continuousAt_id
  | succ k ih =>
    let y₀ := hermitianMatrixReadout (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    let e := hermitianLastCoordinateSplitEquiv k
    let C := fun y ↦ hermitianMatrixOfCoordinates (e y).2.2
    let z := fun y ↦ (C y)⁻¹ *ᵥ (e y).2.1
    let r := fun y ↦ (e y).1-(star (z y) ⬝ᵥ C y *ᵥ z y).re
    have hE := lastCoordinateSplit_readout_one k
    have hC₁ : C y₀=1 := by
      change hermitianMatrixOfCoordinates (e y₀).2.2=1
      rw [show e y₀=_ from hE]
      exact hermitianMatrixOfCoordinates_readout _ Matrix.isHermitian_one
    have hz₀ : z y₀=0 := by simp [z,y₀,e,hE]
    have hr₁ : r y₀=1 := by simp [r,hz₀,y₀,e,hE]
    have hc : Continuous C := (continuous_hermitianMatrixOfCoordinates k).comp
      (continuous_lastCoordinateSplit k).snd.snd
    have hcInv : ContinuousAt Inv.inv (C y₀) := by
      rw [hC₁]
      apply continuousAt_matrix_inv
      rw [Matrix.det_one]
      simp only [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    have hz : ContinuousAt z y₀ :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
        ((hcInv.comp hc.continuousAt).prodMk
          (continuous_lastCoordinateSplit k).snd.fst.continuousAt)
    have hr : ContinuousAt r y₀ := (continuous_lastCoordinateSplit k).fst.continuousAt.sub
      (Complex.continuous_re.continuousAt.comp
        ((continuous_fst.dotProduct continuous_snd).continuousAt.comp
          (hz.star.prodMk ((continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
            (hc.continuousAt.prodMk hz)))))
    have hLog : ContinuousAt (Real.log ∘ r) y₀ :=
      (Real.continuousAt_log (by rw [hr₁]; exact one_ne_zero)).comp hr
    have hRec : ContinuousAt (fun y ↦ ginibreFrameCoordinatesOfGram k (e y).2.2) y₀ := by
      apply ContinuousAt.comp _ (continuous_lastCoordinateSplit k).snd.snd.continuousAt
      change ContinuousAt (ginibreFrameCoordinatesOfGram k) (e y₀).2.2
      rw [show e y₀=_ from hE]
      exact ih
    exact (continuous_lastCoordinateSplit_symm k).continuousAt.comp
      (hLog.prodMk (hz.prodMk hRec))

end NHBandPoisson
