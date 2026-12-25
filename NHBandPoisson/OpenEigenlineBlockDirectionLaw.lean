module

public import NHBandPoisson.EigenlineBlockDirectionLaw
public import NHBandPoisson.OpenBlockUnitary
public import NHBandPoisson.OpenLeftPointwiseEigenlineKernel

/-! The open-chain eigenpair counting measures have the same conditional
within-block direction law as the ring. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L : ℕ}

theorem map_openRightEigenpairCountingMeasure_unitaryBlockMark (U : Fin L → ComplexUnitary (Fin W)) :
    (openRightEigenpairCountingMeasure W L).map (unitaryBlockMark U) = openRightEigenpairCountingMeasure W L := by
  let V (b : Fin L) := (U b).val
  let D := diagonalBlockMatrix V
  let C (A : BandMatrix W L) := D * A * Dᴴ
  let μ := openMatrixLaw W L
  have hC : Measurable C := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hU : Measurable (unitaryBlockMark U) := measurable_conjugateEigenpairMark D
  have hInv : μ.map C = μ := openMatrixLaw_map_diagonalBlock_conjugation V
    (fun b ↦ complexUnitary_mul_conjTranspose (U b))
  have hMap (j : Fin (Fintype.card (Site W L))) :
      (μ.map (indexedRightEigenpair j)).map (unitaryBlockMark U) = μ.map (indexedRightEigenpair j) := by
    let F := indexedRightEigenpair j
    have hF : Measurable F := measurable_indexedRightEigenpair j
    have hEq : unitaryBlockMark U ∘ F = F ∘ C := funext fun A ↦
      (indexedRightEigenpair_diagonalBlock_conjugation V
        (fun b ↦ complexUnitary_conjTranspose_mul (U b)) j A).symm
    rw [Measure.map_map hU hF, hEq, ← Measure.map_map hF hC, hInv]
  change (∑ j : Fin (Fintype.card (Site W L)), μ.map (indexedRightEigenpair j)).map (unitaryBlockMark U) = _
  rw [← Measure.mapₗ_apply_of_measurable hU, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hU, hMap, openRightEigenpairCountingMeasure, μ]

theorem ae_openRightEigenpairCountingMeasure_positiveBlockProjector (hW : 0 < W) :
    ∀ᵐ p ∂openRightEigenpairCountingMeasure W L, p.2 ∈ lineProjector '' {v | totalMass v = 1} ∧
      ∀ b, 0 < markedBlockMass p.2 b :=
  ae_indexedRightEigenpairCounting_positiveBlockProjector (openMatrixLaw W L) hW
    (ae_openCharpoly_separable hW) (ae_open_unit_rightEigenpair_coords_ne_zero hW)

theorem map_openRightEigenpairCountingMeasure_blockCoordinateShares (hW : 0 < W) :
    (openRightEigenpairCountingMeasure W L).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((openRightEigenpairCountingMeasure W L).map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := by
  have : IsFiniteMeasure (openRightEigenpairCountingMeasure W L) := by
    unfold openRightEigenpairCountingMeasure
    infer_instance
  exact map_eigenpairMeasure_blockCoordinateShares_of_unitaryInvariant _ hW
    map_openRightEigenpairCountingMeasure_unitaryBlockMark (ae_openRightEigenpairCountingMeasure_positiveBlockProjector hW)

theorem map_openLeftEigenpairCountingMeasure_blockCoordinateShares (hW : 0 < W) :
    (openLeftEigenpairCountingMeasure W L).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((openLeftEigenpairCountingMeasure W L).map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := by
  rw [openLeftEigenpairCountingMeasure_eq_map]
  exact map_eigenpairMeasure_conjugateSpectralMark_blockCoordinateShares_of_map _
    (map_openRightEigenpairCountingMeasure_blockCoordinateShares hW)

theorem map_cond_openRightEigenpairCountingMeasure_blockCoordinateShares (hW : 0 < W)
    {E : Set (ℂ × (Fin L → ℝ))} (hE : MeasurableSet E) :
    (cond (openRightEigenpairCountingMeasure W L) (spectralAndBlockMasses ⁻¹' E)).map
      (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (cond ((openRightEigenpairCountingMeasure W L).map spectralAndBlockMasses) E).prod
        (blockCoordinateShareLaw W L) := by
  have : IsFiniteMeasure (openRightEigenpairCountingMeasure W L) := by
    unfold openRightEigenpairCountingMeasure
    infer_instance
  exact map_cond_eigenpairMeasure_blockCoordinateShares_of_map _
    (map_openRightEigenpairCountingMeasure_blockCoordinateShares hW) hE

end NHBandPoisson
