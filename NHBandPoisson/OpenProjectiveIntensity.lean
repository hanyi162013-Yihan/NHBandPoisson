module

public import NHBandPoisson.MatrixMarkedPinnedDensity
public import NHBandPoisson.BoxSpectralMinors
public import NHBandPoisson.OpenBoxCoprime

/-! Open paths admit the same projective chart, with the off-diagonal
wraparound entries removed. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

def assembleOpenOffDiagonal (b : OffDiagonalEntry W ℓ → ℂ) : BandMatrix W ℓ :=
  cutPeriodicWrap (assembleOffDiagonal b)

theorem continuous_assembleOpenOffDiagonal (W ℓ : ℕ) :
    Continuous (assembleOpenOffDiagonal (W := W) (ℓ := ℓ)) :=
  (continuous_cutPeriodicWrap W ℓ).comp (continuous_assembleOffDiagonal W ℓ)

theorem openMatrixLaw_eq_map_splitOffDiagonal (W ℓ : ℕ) :
    openMatrixLaw W ℓ=((diagonalLaw W ℓ).prod (offDiagonalLaw W ℓ)).map
      (fun p : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ) ↦
        assembleOpenOffDiagonal p.2+Matrix.diagonal p.1) := by
  rw [← matrixLaw_map_cutPeriodicWrap, matrixLaw_eq_map_split,
    Measure.map_map (continuous_cutPeriodicWrap W ℓ).measurable (continuous_splitAssemble W ℓ).measurable]
  congr 1
  funext p i j
  by_cases h : OpenAdjacent i.1 j.1
  · simp [splitAssemble,assembleOpenOffDiagonal,cutPeriodicWrap,h]
  · have hij : i≠j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
    simp [splitAssemble,assembleOpenOffDiagonal,cutPeriodicWrap,h,Matrix.diagonal_apply_ne _ hij]

theorem ae_open_unit_rightEigenpair_coords_ne_zero (hW : 0<W) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, ∀ z v, totalMass v=1 → RightEigenpair A z v → ∀ i, v i≠0 :=
  (ae_openCharpoly_coprime_principalMinors hW).mono fun _ h _ _ hv he i ↦
    unit_rightEigenpair_coord_ne_zero_of_coprime (h i) hv he

theorem lintegral_open_matrixMarkedPinnedDensity (hW : 0<W) (i : Site W ℓ)
    {H : BandMatrix W ℓ × BandVector W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)), H (A,pinnedCoordinates i (indexedRightEigenpair j A))
      ∂openMatrixLaw W ℓ)=∫⁻ x in pinnedDomain i, ∫⁻ b, pinnedIntensityWeight (assembleOpenOffDiagonal b) i x*
        H (pinnedMatrix (assembleOpenOffDiagonal b) i x,x) ∂offDiagonalLaw W ℓ ∂volume := by
  let O := assembleOpenOffDiagonal (W := W) (ℓ := ℓ)
  have hO := (continuous_assembleOpenOffDiagonal W ℓ).measurable
  have hLaw := openMatrixLaw_eq_map_splitOffDiagonal W ℓ
  exact lintegral_matrixMarkedPinnedDensity_of_split (offDiagonalLaw W ℓ) (openMatrixLaw W ℓ) O hO hLaw
    hW i (ae_good_diagonal_of_split (offDiagonalLaw W ℓ) (openMatrixLaw W ℓ) O hO hLaw
      (ae_openCharpoly_separable hW) (ae_open_unit_rightEigenpair_coords_ne_zero hW)) hH

end NHBandPoisson
