module

public import NHBandPoisson.DiagonalSpectralTraceTilt
public import NHBandPoisson.NormalizedDensityExponentialTilt
public import NHBandPoisson.QuadraticOpenBulkEndpoint
public import NHBandPoisson.ShiftedSpectralMatrixTotalVariation

/-! For either boundary condition the pointwise residual matrix law is
an exponential family with the complex trace as its statistic. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L : ℕ}

theorem shifted_pinnedDiagonalMatrixKernel_eq_traceTilt (hW : 0 < W)
    (O : (OffDiagonalEntry W L → ℂ) → BandMatrix W L) (hO : Measurable O) (i : Site W L)
    (hDiag : ∀ b j, O b j j = 0)
    (hTop : ∀ z, densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z ≠ ⊤)
    (hPos : ∀ z, densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z ≠ 0)
    (z : ℂ) :
    let ν := shiftedSpectralMatrixLaw (pinnedDiagonalMatrixKernel O hO i)
    let d := densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i)
    Integrable (fun A ↦ Real.exp (spectralTraceTilt W z A)) (ν 0) ∧
      (∫ A, Real.exp (spectralTraceTilt W z A) ∂ν 0) =
        Real.exp (3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2) * (d z).toReal / (d 0).toReal ∧
      ν z = (ν 0).tilted (spectralTraceTilt W z) := by
  dsimp only
  let M (p : PinnedDiagonalSample i) := pinnedDiagonalFiberMatrix O i (0,p)
  let ν := pinnedDiagonalSampleKernel O hO i
  let d := densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i)
  let c := -3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2
  let H := spectralTraceTilt (L := L) W z
  let G (A : BandMatrix W L) := Real.exp (H A)
  have hM : Measurable M := (measurable_pinnedDiagonalFiberMatrix O hO i).comp
      (measurable_const.prodMk measurable_id)
  have hH : Measurable H := (continuous_spectralTraceTilt W z).measurable
  have hG : Measurable G := Real.measurable_exp.comp hH
  obtain ⟨hInt, hNormalizer, hTilt⟩ := normalizedDensityMeasure_tilted_of_slice_factor
    (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i)
    (measurable_pinnedDiagonalSliceDensity O hO i) (0,0) 0 z (hPos 0) (hTop 0) (hPos z) (hTop z)
    c (H ∘ M) (hH.comp hM) (pinnedDiagonalSliceDensity_eq_spectralTraceTilt hW O i hDiag z)
  simp only [shifted_pinnedDiagonalMatrixKernel_eq_map_sample O hO i hTop]
  change Integrable G ((ν 0).map M) ∧ (∫ A, G A ∂(ν 0).map M) = _ ∧ (ν z).map M = _
  have hI : Integrable (G ∘ M) (ν 0) := hInt
  refine ⟨(integrable_map_measure hG.aestronglyMeasurable hM.aemeasurable).mpr hI, ?_, ?_⟩
  · rw [integral_map hM.aemeasurable hG.aestronglyMeasurable]
    have hE : ENNReal.ofReal (∫ p, G (M p) ∂ν 0) =
        ((d 0)⁻¹*(ENNReal.ofReal (Real.exp c))⁻¹)*d z := hNormalizer
    have hNonneg : 0 ≤ (∫ p, G (M p) ∂ν 0) := integral_nonneg (fun _ ↦ Real.exp_nonneg _)
    have hR := congrArg ENNReal.toReal hE
    simp only [ENNReal.toReal_ofReal hNonneg, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_neg] at hR
    rw [hR]
    have hc : -c = 3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2 := by dsimp [c]; ring
    rw [hc, div_eq_mul_inv]
    ring
  · rw [show ν z = (ν 0).tilted (H ∘ M) from hTilt, map_tilted_comp_of_measurable _ hM hH]

theorem shifted_ringPointwiseSpectralMatrixKernel_eq_traceTilt (hW : 0 < W) (hL : 4 ≤ L)
    (i : Site W L) (z : ℂ) :
    let ν := shiftedSpectralMatrixLaw (ringPointwiseSpectralMatrixKernel i)
    Integrable (fun A ↦ Real.exp (spectralTraceTilt W z A)) (ν 0) ∧
      (∫ A, Real.exp (spectralTraceTilt W z A) ∂ν 0) =
        Real.exp (3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2) * (finiteRingDensity W L z).toReal /
          (finiteRingDensity W L 0).toReal ∧
      ν z = (ν 0).tilted (spectralTraceTilt W z) := by
  simpa only [ringPointwiseSpectralMatrixKernel, pinnedDiagonalSlicePartition_eq_ringDensity hW hL]
    using shifted_pinnedDiagonalMatrixKernel_eq_traceTilt hW assembleOffDiagonal
      (continuous_assembleOffDiagonal W L).measurable i (fun b j ↦ by simp [assembleOffDiagonal])
      (ringPinnedDiagonalSlicePartition_ne_top hW hL i)
      (fun w ↦ (ringPinnedDiagonalSlicePartition_pos hW hL i w).ne') z

theorem shifted_openPointwiseSpectralMatrixKernel_eq_traceTilt (hW : 0 < W) (hL : 0 < L)
    (i : Site W L) (z : ℂ) :
    let ν := shiftedSpectralMatrixLaw (openPointwiseSpectralMatrixKernel i)
    Integrable (fun A ↦ Real.exp (spectralTraceTilt W z A)) (ν 0) ∧
      (∫ A, Real.exp (spectralTraceTilt W z A) ∂ν 0) =
        Real.exp (3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2) * (finiteOpenDensity W L z).toReal /
          (finiteOpenDensity W L 0).toReal ∧
      ν z = (ν 0).tilted (spectralTraceTilt W z) := by
  simpa only [openPointwiseSpectralMatrixKernel, pinnedDiagonalSlicePartition_eq_openDensity hW hL]
    using shifted_pinnedDiagonalMatrixKernel_eq_traceTilt hW assembleOpenOffDiagonal
      (continuous_assembleOpenOffDiagonal W L).measurable i
      (fun b j ↦ by simp [assembleOpenOffDiagonal, cutPeriodicWrap, assembleOffDiagonal])
      (openPinnedDiagonalSlicePartition_ne_top hW hL i)
      (fun w ↦ (openPinnedDiagonalSlicePartition_pos hW hL i w).ne') z

end NHBandPoisson

