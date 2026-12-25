module

public import NHBandPoisson.SelectedEigenlineCoordinateCovariance
public import NHBandPoisson.OpenEigenlineBlockDirectionLaw
public import NHBandPoisson.ConditionedObservationLaw

/-! The exact shared-block covariance holds for selected pairs on the
ring and open chain under positive-probability invariant conditioning. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def gaussianBlockBandLaw (ordinaryOpen : Bool) (W L : ℕ) : Measure (BandMatrix W L) :=
  if ordinaryOpen then openMatrixLaw W L else matrixLaw W L

instance (ordinaryOpen : Bool) (W L : ℕ) : IsProbabilityMeasure (gaussianBlockBandLaw ordinaryOpen W L) := by
  cases ordinaryOpen <;> dsimp [gaussianBlockBandLaw] <;> infer_instance

set_option maxHeartbeats 1200000 in
theorem measurePreserving_gaussianBlockBandLaw_unitaryBlockConjugation {W L : ℕ}
    (ordinaryOpen : Bool) (U : BlockUnitaryFamily W L) :
    MeasurePreserving (unitaryBlockConjugation U) (gaussianBlockBandLaw ordinaryOpen W L)
      (gaussianBlockBandLaw ordinaryOpen W L) := by
  cases ordinaryOpen
  · exact measurePreserving_unitaryBlockConjugation U
  · let V (b : Fin L) := (U b).val
    let D := diagonalBlockMatrix V
    change MeasurePreserving (fun A : BandMatrix W L ↦ D * A * Dᴴ) (openMatrixLaw W L) (openMatrixLaw W L)
    exact ⟨((continuous_const.mul continuous_id).mul continuous_const).measurable,
      openMatrixLaw_map_diagonalBlock_conjugation V (fun b ↦ complexUnitary_mul_conjTranspose (U b))⟩

theorem ae_gaussianBlockBandLaw_hasPositiveOrientedBlockRepresentatives {W L : ℕ}
    (ordinaryOpen : Bool) (hW : 0 < W) (hL : 4 ≤ L) :
    ∀ᵐ A ∂gaussianBlockBandLaw ordinaryOpen W L, HasPositiveOrientedBlockRepresentatives A := by
  let : NeZero L := ⟨by omega⟩
  cases ordinaryOpen
  · exact ae_hasPositiveOrientedBlockRepresentatives_of_adjoint (matrixLaw W L) hW
      ⟨(continuous_adjoint W L).measurable, matrixLaw_map_adjoint W L⟩
      (ae_charpoly_separable hW) (ae_unit_rightEigenpair_coords_ne_zero hW hL)
  · exact ae_hasPositiveOrientedBlockRepresentatives_of_adjoint (openMatrixLaw W L) hW
      ⟨(continuous_adjoint W L).measurable, openMatrixLaw_map_adjoint W L⟩
      (ae_openCharpoly_separable hW) (ae_open_unit_rightEigenpair_coords_ne_zero hW)

set_option maxHeartbeats 2100000 in
theorem covariance_scaled_selectedOrientedEigenlineCoordinateShare_conditioned
    {n L : ℕ} (ordinaryOpen : Bool) (hL : 4 ≤ L) {E : Set (BandMatrix (n + 2) L)}
    (hE : MeasurableSet E) (hEPos : gaussianBlockBandLaw ordinaryOpen (n + 2) L E ≠ 0)
    (hEInv : ∀ U : BlockUnitaryFamily (n + 2) L, unitaryBlockConjugation U ⁻¹' E = E)
    (left left' : Bool) {s t : BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L))}
    (hs : Measurable s) (ht : Measurable t)
    (hsInv : ∀ U A, s (unitaryBlockConjugation U A) = s A)
    (htInv : ∀ U A, t (unitaryBlockConjugation U A) = t A)
    (b : Fin L) (i j : Fin (n + 2)) :
    let μ := cond (gaussianBlockBandLaw ordinaryOpen (n + 2) L) E
    let W : ℝ := n + 2
    let rMean := ∫ A, blockProjectorDirectionOverlap (indexedOrientedEigenpair left (s A) A).2
      (indexedOrientedEigenpair left' (t A) A).2 b ∂μ
    covariance (fun A ↦ W * selectedOrientedEigenlineCoordinateShare left s b i A)
      (fun A ↦ W * selectedOrientedEigenlineCoordinateShare left' t b j A) μ =
      if i = j then (W * rMean - 1) / (W + 1) else (1 - W * rMean) / ((W - 1) * (W + 1)) := by
  intro μ W rMean
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure hEPos
  have hU (U : BlockUnitaryFamily (n + 2) L) : μ.map (unitaryBlockConjugation U) = μ := by
    have h := cond_map_of_measurePreserving (measurePreserving_gaussianBlockBandLaw_unitaryBlockConjugation ordinaryOpen U) hE
    rw [hEInv U] at h
    exact h
  have hSupp : ∀ᵐ A ∂μ, HasPositiveOrientedBlockRepresentatives A := cond_absolutelyContinuous.ae_le
    (ae_gaussianBlockBandLaw_hasPositiveOrientedBlockRepresentatives ordinaryOpen (by omega) hL)
  exact covariance_scaled_selectedOrientedEigenlineCoordinateShare_of_invariant μ hU hSupp left left'
    hs ht hsInv htInv b i j

end NHBandPoisson
