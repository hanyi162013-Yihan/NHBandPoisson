module

public import NHBandPoisson.RowRadialResponse
public import NHBandPoisson.ResolventTrace

/-! The radial-tail normalization of the total exterior row average. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem integral_expectedSpectrum (μ : Measure (BandMatrix W ℓ)) {F : ℂ → ℂ}
    (hF : Measurable F) (hI : Integrable F (expectedSpectrum μ)) :
    (∫ w, F w ∂expectedSpectrum μ) = ∫ A, ∑ j, F (orderedEigenvalues A j) ∂μ := by
  have hI' (j : Fin (Fintype.card (Site W ℓ))) :
      Integrable F (μ.map (fun A ↦ orderedEigenvalues A j)) :=
    integrable_finsetSum_measure.mp hI j (Finset.mem_univ j)
  have hA' (j : Fin (Fintype.card (Site W ℓ))) :
      Integrable (fun A : BandMatrix W ℓ ↦ F (orderedEigenvalues A j)) μ :=
    (integrable_map_measure hF.aestronglyMeasurable
      (measurable_orderedEigenvalues.eval (a := j)).aemeasurable).mp (hI' j)
  unfold expectedSpectrum
  rw [integral_finsetSum_measure (fun j _ ↦ hI' j), integral_finsetSum _ (fun j _ ↦ hA' j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_map
    (measurable_orderedEigenvalues.eval (a := j)).aemeasurable hF.aestronglyMeasurable

theorem ae_ring_shiftedBandMatrix_det_ne_zero (hW : 0 < W) (z : ℂ) :
    ∀ᵐ A ∂matrixLaw W ℓ, (shiftedBandMatrix A z).det ≠ 0 := by
  filter_upwards [ae_ring_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W ℓ)) z] with A h
  exact h

theorem ae_open_shiftedBandMatrix_det_ne_zero (hW : 0 < W) (z : ℂ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, (shiftedBandMatrix A z).det ≠ 0 := by
  filter_upwards [ae_open_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W ℓ)) z] with A h
  exact h

private theorem sum_exteriorGaussianRowAverage_eq_integral_ratio
    (μ : Measure (BandMatrix W ℓ)) (P : BoxEntrySupport W ℓ) [DecidablePred P] (z : ℂ)
    (hR : ∀ i, (∫ A, resolventRowResponse A z i ∂μ) = exteriorGaussianRowAverage P z i)
    (hM : ∀ i, Integrable (fun A ↦ resolventRowResponse A z i) μ)
    (hD : ∀ᵐ A ∂μ, (shiftedBandMatrix A z).det ≠ 0)
    (hI : Integrable (fun w : ℂ ↦ w / (w - z)) (expectedSpectrum μ)) :
    (∑ i, exteriorGaussianRowAverage P z i) = ∫ w, w / (w - z) ∂expectedSpectrum μ := by
  simp_rw [← hR]
  have hF : Measurable (fun w : ℂ ↦ w / (w - z)) := measurable_id.div (measurable_id.sub_const z)
  rw [← integral_finsetSum _ (fun i _ ↦ hM i), integral_expectedSpectrum μ hF hI]
  apply integral_congr_ae
  filter_upwards [hD] with A hA
  exact sum_resolvent_response_eq_sum_spectral_ratio A z hA

/-- The total exterior Gaussian row average equals the expected radial
eigenvalue count for the periodic ensemble. -/
theorem sum_ringExteriorGaussianRowAverage_eq_spectralTail (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) :
    (∑ i : Site W ℓ, exteriorGaussianRowAverage (fun p ↦ Adjacent p.1.1 p.2.1) z i) =
      ((expectedSpectrum (matrixLaw W ℓ)).real {w : ℂ | ‖z‖ < ‖w‖} : ℂ) := by
  rw [sum_exteriorGaussianRowAverage_eq_integral_ratio (matrixLaw W ℓ) _ z
    (integral_ringResolventRowResponse_eq_exterior hW z)
    (integrable_ringResolventRowResponse hW z)
    (ae_ring_shiftedBandMatrix_det_ne_zero hW z) (integrable_ratio_expectedSpectrum_ring hW hℓ z)]
  exact integral_ratio_expectedSpectrum_ring hW hℓ z

/-- The total exterior Gaussian row average equals the expected radial
eigenvalue count for an ordinary open chain. -/
theorem sum_openExteriorGaussianRowAverage_eq_spectralTail (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) :
    (∑ i : Site W ℓ, exteriorGaussianRowAverage (fun p ↦ OpenAdjacent p.1.1 p.2.1) z i) =
      ((expectedSpectrum (openMatrixLaw W ℓ)).real {w : ℂ | ‖z‖ < ‖w‖} : ℂ) := by
  rw [sum_exteriorGaussianRowAverage_eq_integral_ratio (openMatrixLaw W ℓ) _ z
    (integral_openResolventRowResponse_eq_exterior hW z)
    (integrable_openResolventRowResponse hW z)
    (ae_open_shiftedBandMatrix_det_ne_zero hW z) (integrable_ratio_expectedSpectrum_open hW hℓ z)]
  exact integral_ratio_expectedSpectrum_open hW hℓ z

end NHBandPoisson
