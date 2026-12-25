module

public import NHBandPoisson.MeanSpectralDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Gaussian box eigenvalues avoid any fixed planar null set, including
the boundary of a disk. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_eigenvalues_notMem_of_expectedSpectrum_zero (μ : Measure (BandMatrix W ℓ))
    {S : Set ℂ} (hS : MeasurableSet S) (h : expectedSpectrum μ S=0) :
    ∀ᵐ A ∂μ, ∀ j, orderedEigenvalues A j∉S := by
  rw [ae_all_iff]
  intro j
  let f (A : BandMatrix W ℓ) := orderedEigenvalues A j
  have hF : Measurable f := measurable_orderedEigenvalues.eval (a := j)
  have hLe : μ.map f S≤expectedSpectrum μ S := by
    unfold expectedSpectrum
    rw [Measure.finsetSum_apply]
    exact Finset.single_le_sum
      (f := fun i : Fin (Fintype.card (Site W ℓ)) ↦ (μ.map (fun A ↦ orderedEigenvalues A i)) S)
      (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  have h₀ : μ.map f S=0 := le_antisymm (hLe.trans_eq h) zero_le
  rw [Measure.map_apply hF hS] at h₀
  rw [ae_iff]
  simpa only [not_not,Set.preimage] using h₀

theorem ae_ring_eigenvalues_notMem_null (hW : 0<W) (hℓ : 0<ℓ)
    {S : Set ℂ} (hS : MeasurableSet S) (hNull : (volume : Measure ℂ) S=0) :
    ∀ᵐ A ∂matrixLaw W ℓ, ∀ j, orderedEigenvalues A j∉S := by
  apply ae_eigenvalues_notMem_of_expectedSpectrum_zero _ hS
  rw [expectedSpectrum_matrixLaw_apply hW hℓ hS,Measure.restrict_eq_zero.mpr hNull,lintegral_zero_measure,mul_zero]

theorem ae_open_eigenvalues_notMem_null (hW : 0<W) (hℓ : 0<ℓ)
    {S : Set ℂ} (hS : MeasurableSet S) (hNull : (volume : Measure ℂ) S=0) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, ∀ j, orderedEigenvalues A j∉S := by
  apply ae_eigenvalues_notMem_of_expectedSpectrum_zero _ hS
  rw [expectedSpectrum_openMatrixLaw_apply hW hℓ hS,Measure.restrict_eq_zero.mpr hNull,lintegral_zero_measure,mul_zero]

theorem ae_ring_eigenvalues_notMem_sphere (hW : 0<W) (hℓ : 0<ℓ) (c : ℂ) (r : ℝ) :
    ∀ᵐ A ∂matrixLaw W ℓ, ∀ j, orderedEigenvalues A j∉sphere c r :=
  ae_ring_eigenvalues_notMem_null hW hℓ isClosed_sphere.measurableSet (Measure.addHaar_sphere _ c r)

theorem ae_open_eigenvalues_notMem_sphere (hW : 0<W) (hℓ : 0<ℓ) (c : ℂ) (r : ℝ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, ∀ j, orderedEigenvalues A j∉sphere c r :=
  ae_open_eigenvalues_notMem_null hW hℓ isClosed_sphere.measurableSet (Measure.addHaar_sphere _ c r)

end NHBandPoisson
