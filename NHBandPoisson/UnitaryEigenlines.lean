module

public import NHBandPoisson.BlockUnitary
public import NHBandPoisson.Intensity

/-! Transport marked right eigenlines under block unitary conjugation. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lineProjector_mulVec (D : BandMatrix W ℓ) (v : BandVector W ℓ) :
    lineProjector (D *ᵥ v) = D * lineProjector v * Dᴴ := by
  unfold lineProjector
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext j
  simp only [Complex.conjCLE_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, map_mul,
    Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem charpoly_unitary_conjugation (D A : BandMatrix W ℓ) (hD : Dᴴ * D = 1) :
    (D * A * Dᴴ).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hD, Matrix.one_mul]

theorem rightEigenpair_unitary_conjugation (D A : BandMatrix W ℓ) (hD : Dᴴ * D = 1)
    {z : ℂ} {v : BandVector W ℓ} (h : RightEigenpair A z v) :
    RightEigenpair (D * A * Dᴴ) z (D *ᵥ v) := by
  change (D * A * Dᴴ) *ᵥ (D *ᵥ v) = z • (D *ᵥ v)
  have he : (D * A * Dᴴ) * D = D * A := by
    rw [Matrix.mul_assoc, hD, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, show A *ᵥ v = z • v from h,
    Matrix.mulVec_smul]

/-- Transform the projector component of a mark by the same unitary conjugation. -/
def conjugateEigenpairMark (D : BandMatrix W ℓ) (p : EigenpairMark W ℓ) : EigenpairMark W ℓ :=
  (p.1, D * p.2 * Dᴴ)

theorem measurable_conjugateEigenpairMark (D : BandMatrix W ℓ) :
    Measurable (conjugateEigenpairMark D) :=
  (continuous_fst.prodMk ((continuous_const.mul continuous_snd).mul continuous_const)).measurable

theorem indexedRightEigenpair_diagonalBlock_conjugation
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, (U b)ᴴ * U b = 1)
    (j : Fin (Fintype.card (Site W ℓ))) (A : BandMatrix W ℓ) :
    indexedRightEigenpair j (diagonalBlockMatrix U * A * (diagonalBlockMatrix U)ᴴ) =
      conjugateEigenpairMark (diagonalBlockMatrix U) (indexedRightEigenpair j A) := by
  let D := diagonalBlockMatrix U
  let B := D * A * Dᴴ
  have hD : Dᴴ * D = 1 := diagonalBlockMatrix_conjTranspose_mul U hU
  have hpoly : B.charpoly = A.charpoly := charpoly_unitary_conjugation D A hD
  have heig : orderedEigenvalues B = orderedEigenvalues A := orderedEigenvalues_eq_of_charpoly_eq hpoly
  change (orderedEigenvalues B j, orderedRightLine B j) =
    (orderedEigenvalues A j, D * orderedRightLine A j * Dᴴ)
  rw [heig]
  congr 1
  by_cases hs : A.charpoly.Separable
  · have hs' : B.charpoly.Separable := hpoly ▸ hs
    obtain ⟨v, hv, hAv, hPA⟩ := orderedRightLine_spec hs j
    obtain ⟨w, hw, hBw, hPB⟩ := orderedRightLine_spec hs' j
    have hDv : totalMass (D *ᵥ v) = 1 := (totalMass_diagonalBlockMatrix_mulVec U hU v).trans hv
    have hDB : RightEigenpair B (orderedEigenvalues B j) (D *ᵥ v) := by
      rw [heig]
      exact rightEigenpair_unitary_conjugation D A hD hAv
    rw [hPB, hPA, ← lineProjector_mulVec]
    exact rightEigenpair_lineProjector_unique hs' hw hDv hBw hDB
  · have hn : ¬ B.charpoly.Separable := fun h ↦ hs (hpoly ▸ h)
    simp [orderedRightLine, hs, hn]

/-- Invariance of the marked eigenpair intensity under independent changes of
orthonormal basis in the blocks. -/
theorem lintegral_rightEigenpairIntensity_conjugation
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (hU' : ∀ b, (U b)ᴴ * U b = 1) {F : EigenpairMark W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (conjugateEigenpairMark (diagonalBlockMatrix U) p) ∂rightEigenpairIntensity W ℓ) =
      ∫⁻ p, F p ∂rightEigenpairIntensity W ℓ := by
  let D := diagonalBlockMatrix U
  let C (A : BandMatrix W ℓ) := D * A * Dᴴ
  have hC : Measurable C := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hmap : (matrixLaw W ℓ).map C = matrixLaw W ℓ :=
    matrixLaw_map_diagonalBlock_conjugation U hU
  have hm : Measurable (fun p ↦ F (conjugateEigenpairMark D p)) :=
    hF.comp (measurable_conjugateEigenpairMark D)
  rw [rightEigenpairIntensity, lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  rw [rightEigenpairCountingMeasure, lintegral_finsetSum_measure, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro j _
  have hj := measurable_indexedRightEigenpair j
  have hJ : Measurable (fun A ↦ F (indexedRightEigenpair j A)) := hF.comp hj
  rw [lintegral_map hm hj, lintegral_map hF hj]
  calc
    _ = ∫⁻ A, F (indexedRightEigenpair j (C A)) ∂matrixLaw W ℓ := by
      apply lintegral_congr
      intro A
      rw [show indexedRightEigenpair j (C A) = _ from indexedRightEigenpair_diagonalBlock_conjugation U hU' j A]
    _ = ∫⁻ A, F (indexedRightEigenpair j A) ∂(matrixLaw W ℓ).map C := (lintegral_map hJ hC).symm
    _ = _ := by rw [hmap]

end NHBandPoisson
