module

public import NHBandPoisson.ProjectiveIntensity

/-! The pinned change of variables also transports an observable that
depends on the matrix, rather than only on the eigenline coordinates. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lintegral_indexed_matrixMarkedPinnedCoordinates_of_split
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
    (μ : Measure (BandMatrix W ℓ)) (O : β → BandMatrix W ℓ) (hO : Measurable O)
    (hLaw : μ=((diagonalLaw W ℓ).prod ν).map (fun p : BandVector W ℓ × β ↦ O p.2+Matrix.diagonal p.1))
    (hW : 0<W) (i : Site W ℓ) (j : Fin (Fintype.card (Site W ℓ)))
    (hGood : ∀ᵐ b ∂ν, ∀ᵐ d ∂diagonalLaw W ℓ, d∈goodBranchDiagonal (O b) j)
    {H : BandMatrix W ℓ × BandVector W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, H (A,pinnedCoordinates i (indexedRightEigenpair j A)) ∂μ)=
      ∫⁻ b, ∫⁻ x in pinnedBranch (O b) i j,
        ENNReal.ofReal |(fderiv ℝ (pinnedDiagonal (O b) i) x).det| *
          (diagonalDensity W ℓ (pinnedDiagonal (O b) i x)*
            H (pinnedMatrix (O b) i x,x)) ∂volume ∂ν := by
  let P (A : BandMatrix W ℓ) := pinnedCoordinates i (indexedRightEigenpair j A)
  let F (A : BandMatrix W ℓ) := H (A,P A)
  have hP : Measurable P := (measurable_pinnedCoordinates i).comp (measurable_indexedRightEigenpair j)
  have hF : Measurable F := hH.comp (measurable_id.prodMk hP)
  change (∫⁻ A, F A ∂μ)=_
  let A (p : BandVector W ℓ × β) := O p.2+Matrix.diagonal p.1
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro r
    apply Measurable.of_eval
    intro c
    have hD : Continuous (fun d : BandVector W ℓ ↦ (Matrix.diagonal d) r c) :=
      continuous_id.matrix_diagonal.matrix_elem r c
    exact ((hO.comp measurable_snd).eval_matrix (i := r) (j := c)).add
      (hD.measurable.comp measurable_fst)
  rw [hLaw,lintegral_map hF hA]
  have hS : Measurable (fun p : BandVector W ℓ × β ↦ F (A p)) := hF.comp hA
  rw [lintegral_prod_symm' _ hS]
  apply lintegral_congr_ae
  filter_upwards [hGood] with b hb
  let B := O b
  let t := goodBranchDiagonal B j
  let J (x : BandVector W ℓ) := H (pinnedMatrix B i x,x)
  have ht : MeasurableSet t := measurableSet_goodBranchDiagonal B j
  change (∫⁻ d, F (B+Matrix.diagonal d) ∂diagonalLaw W ℓ)=_
  calc
    _ = ∫⁻ d in t, F (B+Matrix.diagonal d) ∂diagonalLaw W ℓ := by
      rw [Measure.restrict_eq_self_of_ae_mem hb]
    _ = ∫⁻ d in t, diagonalDensity W ℓ d*F (B+Matrix.diagonal d) ∂volume := by
      rw [diagonalLaw_eq_withDensity hW]
      exact setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_diagonalDensity W ℓ)
        (hF.comp (continuous_const.add continuous_id.matrix_diagonal).measurable) ht
    _ = ∫⁻ d in t, diagonalDensity W ℓ d*J (P (B+Matrix.diagonal d)) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem ht] with d hd
      have he := (pinnedCoordinates_mem_branch B i j hd).2
      change pinnedDiagonal B i (P (B+Matrix.diagonal d))=d at he
      have hA : pinnedMatrix B i (P (B+Matrix.diagonal d))=B+Matrix.diagonal d :=
        congrArg (fun y ↦ B+Matrix.diagonal y) he
      simp only [J,F,hA]
    _ = _ := pinnedBranch_weighted_lintegral B i j volume (diagonalDensity W ℓ) J

theorem lintegral_indexed_matrixMarkedPinnedCoordinates (hW : 0<W) (hℓ : 4≤ℓ)
    (i : Site W ℓ) (j : Fin (Fintype.card (Site W ℓ)))
    {H : BandMatrix W ℓ × BandVector W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, H (A,pinnedCoordinates i (indexedRightEigenpair j A)) ∂matrixLaw W ℓ)=
      ∫⁻ b, ∫⁻ x in pinnedBranch (assembleOffDiagonal b) i j,
        ENNReal.ofReal |(fderiv ℝ (pinnedDiagonal (assembleOffDiagonal b) i) x).det| *
          (diagonalDensity W ℓ (pinnedDiagonal (assembleOffDiagonal b) i x)*
            H (pinnedMatrix (assembleOffDiagonal b) i x,x)) ∂volume ∂offDiagonalLaw W ℓ :=
  lintegral_indexed_matrixMarkedPinnedCoordinates_of_split (offDiagonalLaw W ℓ) (matrixLaw W ℓ)
    assembleOffDiagonal (continuous_assembleOffDiagonal W ℓ).measurable (matrixLaw_eq_map_split W ℓ)
    hW i j (ae_good_diagonal_given_offDiagonal hW hℓ j) hH

end NHBandPoisson
