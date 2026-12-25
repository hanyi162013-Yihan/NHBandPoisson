module

public import NHBandPoisson.ProjectiveBranchInverse
public import NHBandPoisson.DiagonalDensity

/-! Integrating the pinned chart against the actual Gaussian matrix law. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_good_diagonal_of_split {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
    (μ : Measure (BandMatrix W ℓ)) (O : β → BandMatrix W ℓ) (hO : Measurable O)
    (hLaw : μ=((diagonalLaw W ℓ).prod ν).map (fun p : BandVector W ℓ × β ↦ O p.2+Matrix.diagonal p.1))
    (hSep : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hCoord : ∀ᵐ A ∂μ, ∀ (z : ℂ) (v : BandVector W ℓ),
      totalMass v=1 → RightEigenpair A z v → ∀ k, v k≠0)
    (j : Fin (Fintype.card (Site W ℓ))) :
    ∀ᵐ b ∂ν, ∀ᵐ d ∂diagonalLaw W ℓ, d∈goodBranchDiagonal (O b) j := by
  let G : Set (BandMatrix W ℓ) := {A | A.charpoly.Separable ∧
    ∀ k, 0 < (orderedRightLine A j k k).re}
  have hG : MeasurableSet G := by
    have he : G = {A : BandMatrix W ℓ | A.charpoly.Separable} ∩
        ⋂ k : Site W ℓ, {A | 0 < (orderedRightLine A j k k).re} := by
      ext A
      simp [G]
    rw [he]
    exact measurableSet_charpoly_separable.inter (MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp
        ((measurable_orderedRightLine j).eval_matrix (i := k) (j := k))))
  have ha : ∀ᵐ A ∂μ, A ∈ G := by
    filter_upwards [hSep,hCoord] with A hA hcoord
    refine ⟨hA, fun k ↦ ?_⟩
    obtain ⟨v, hv, he, hP⟩ := orderedRightLine_spec hA j
    rw [hP, lineProjector_apply_diag]
    exact sq_pos_of_pos (norm_pos_iff.2 (hcoord _ _ hv he k))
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
  rw [hLaw] at ha
  have ha' : ∀ᵐ p ∂(diagonalLaw W ℓ).prod ν, A p∈G :=
    (ae_map_iff (p := fun A ↦ A∈G) hA.aemeasurable hG).1 ha
  let good (d : BandVector W ℓ) (b : β) := d∈goodBranchDiagonal (O b) j
  have hs : MeasurableSet {p : BandVector W ℓ × β | good p.1 p.2} := hG.preimage hA
  exact (Measure.ae_ae_comm (p:=good) hs).1 ((Measure.ae_prod_iff_ae_ae hs).1 ha')

theorem ae_good_diagonal_given_offDiagonal (hW : 0 < W) (hℓ : 4 ≤ ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    ∀ᵐ b ∂offDiagonalLaw W ℓ, ∀ᵐ d ∂diagonalLaw W ℓ,
      d ∈ goodBranchDiagonal (assembleOffDiagonal b) j :=
  ae_good_diagonal_of_split (offDiagonalLaw W ℓ) (matrixLaw W ℓ) assembleOffDiagonal
    (continuous_assembleOffDiagonal W ℓ).measurable (matrixLaw_eq_map_split W ℓ)
    (ae_charpoly_separable hW) (ae_unit_rightEigenpair_coords_ne_zero hW hℓ) j

/-- Exact integral over the pinned chart of a single labelled eigenpair. -/
theorem lintegral_indexed_pinnedCoordinates (hW : 0 < W) (hℓ : 4 ≤ ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) {F : BandVector W ℓ → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ A, F (pinnedCoordinates i (indexedRightEigenpair j A)) ∂matrixLaw W ℓ) =
      ∫⁻ b, ∫⁻ x in pinnedBranch (assembleOffDiagonal b) i j,
        ENNReal.ofReal |(fderiv ℝ (pinnedDiagonal (assembleOffDiagonal b) i) x).det| *
          (diagonalDensity W ℓ (pinnedDiagonal (assembleOffDiagonal b) i x) * F x)
        ∂(volume : Measure (BandVector W ℓ)) ∂offDiagonalLaw W ℓ := by
  have hm : Measurable (fun A : BandMatrix W ℓ ↦
      F (pinnedCoordinates i (indexedRightEigenpair j A))) :=
    hF.comp ((measurable_pinnedCoordinates i).comp (measurable_indexedRightEigenpair j))
  rw [matrixLaw_eq_map_split, lintegral_map hm (continuous_splitAssemble W ℓ).measurable]
  have hm' : Measurable (fun p : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ) ↦
      F (pinnedCoordinates i (indexedRightEigenpair j (splitAssemble p)))) :=
    hm.comp (continuous_splitAssemble W ℓ).measurable
  rw [lintegral_prod_symm' _ hm']
  apply lintegral_congr_ae
  filter_upwards [ae_good_diagonal_given_offDiagonal hW hℓ j] with b hb
  let O := assembleOffDiagonal b
  let t := goodBranchDiagonal O j
  have ht : MeasurableSet t := measurableSet_goodBranchDiagonal O j
  change (∫⁻ d, F (pinnedCoordinates i (indexedRightEigenpair j (O + Matrix.diagonal d)))
    ∂diagonalLaw W ℓ) = _
  calc
    _ = ∫⁻ d in t, F (pinnedCoordinates i (indexedRightEigenpair j (O + Matrix.diagonal d)))
        ∂diagonalLaw W ℓ := by rw [Measure.restrict_eq_self_of_ae_mem hb]
    _ = ∫⁻ d in t, diagonalDensity W ℓ d *
        F (pinnedCoordinates i (indexedRightEigenpair j (O + Matrix.diagonal d))) ∂volume := by
      rw [diagonalLaw_eq_withDensity hW]
      have hM : Measurable (fun d : BandVector W ℓ ↦ O + Matrix.diagonal d) :=
        (continuous_const.add continuous_id.matrix_diagonal).measurable
      have ho : Measurable (fun d : BandVector W ℓ ↦
          F (pinnedCoordinates i (indexedRightEigenpair j (O + Matrix.diagonal d)))) := hm.comp hM
      exact setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_diagonalDensity W ℓ) ho ht
    _ = _ := pinnedBranch_weighted_lintegral O i j volume (diagonalDensity W ℓ) F

/-- Pinned-chart form of the expected eigenpair intensity. The right side is
the diagonal Jacobian formula averaged over the independent off-diagonal law. -/
theorem lintegral_countingMeasure_pinnedCoordinates (hW : 0 < W) (hℓ : 4 ≤ ℓ) (i : Site W ℓ)
    {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (pinnedCoordinates i p) ∂rightEigenpairCountingMeasure W ℓ) =
      ∑ j : Fin (Fintype.card (Site W ℓ)),
        ∫⁻ b, ∫⁻ x in pinnedBranch (assembleOffDiagonal b) i j,
          ENNReal.ofReal |(fderiv ℝ (pinnedDiagonal (assembleOffDiagonal b) i) x).det| *
            (diagonalDensity W ℓ (pinnedDiagonal (assembleOffDiagonal b) i x) * F x)
          ∂(volume : Measure (BandVector W ℓ)) ∂offDiagonalLaw W ℓ := by
  rw [rightEigenpairCountingMeasure, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro j _
  have hObs : Measurable (fun p : EigenpairMark W ℓ ↦ F (pinnedCoordinates i p)) :=
    hF.comp (measurable_pinnedCoordinates i)
  rw [lintegral_map hObs (measurable_indexedRightEigenpair j)]
  exact lintegral_indexed_pinnedCoordinates hW hℓ i j hF

end NHBandPoisson
