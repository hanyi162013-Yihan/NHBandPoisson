module

public import NHBandPoisson.PointwiseSpectralKernelRegularity
public import NHBandPoisson.PointwiseSpectralKernelUniqueness

/-! The constrained matrix and its two eigenlines have a joint conditional
law on every complex spectral slice. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Obtain the left and right line projectors from a constrained matrix. -/
noncomputable def spectralEigenlineMatrixKernel (K : Kernel ℂ (BandMatrix W ℓ))
    (i : Site W ℓ) : Kernel ℂ (TwoLineMatrixMark W ℓ) :=
  (Kernel.id ×ₖ K).map (jointEigenlineMatrixMark i)

instance (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K] (i : Site W ℓ) :
    IsMarkovKernel (spectralEigenlineMatrixKernel K i) :=
  Kernel.IsMarkovKernel.map _ (measurable_jointEigenlineMatrixMark i)

theorem lintegral_spectralEigenlineMatrixKernel
    (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K] (i : Site W ℓ)
    (z : ℂ) {F : ℂ × TwoLineMatrixMark W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A,F (z,jointEigenlineMatrixMark i (z,A)) ∂K z)=
      ∫⁻ p,F (z,p) ∂spectralEigenlineMatrixKernel K i z := by
  let M := jointEigenlineMatrixMark i
  let G (p : ℂ × BandMatrix W ℓ) := F (z,M p)
  have hM : Measurable M := measurable_jointEigenlineMatrixMark i
  have hG : Measurable G := hF.comp (measurable_const.prodMk hM)
  have hFz : Measurable (fun p : TwoLineMatrixMark W ℓ ↦ F (z,p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  unfold spectralEigenlineMatrixKernel
  rw [Kernel.lintegral_map _ hM _ hFz]
  exact (Kernel.lintegral_id_prod hG K z).symm

theorem lintegral_ringPointwiseJointEigenpairIntensity (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {F : ℂ × TwoLineMatrixMark W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,
      let z := orderedEigenvalues A j
      F (z,jointEigenlineMatrixMark i (z,A)) ∂matrixLaw W ℓ)=
      ∫⁻ z,finiteRingDensity W ℓ z*∫⁻ p,F (z,p)
        ∂spectralEigenlineMatrixKernel (ringPointwiseSpectralMatrixKernel i) i z := by
  let : IsMarkovKernel (ringPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_ringPointwiseSpectralMatrixKernel hW hℓ i
  have hL : Measurable (fun p : ℂ × BandMatrix W ℓ ↦ F (p.1,jointEigenlineMatrixMark i p)) :=
    hF.comp (measurable_fst.prodMk (measurable_jointEigenlineMatrixMark i))
  rw [lintegral_ringPointwiseSpectralMatrixKernel hW hℓ i hL]
  simp_rw [lintegral_spectralEigenlineMatrixKernel (ringPointwiseSpectralMatrixKernel i) i _ hF]

theorem lintegral_openPointwiseJointEigenpairIntensity (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ)
    {F : ℂ × TwoLineMatrixMark W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,
      let z := orderedEigenvalues A j
      F (z,jointEigenlineMatrixMark i (z,A)) ∂openMatrixLaw W ℓ)=
      ∫⁻ z,finiteOpenDensity W ℓ z*∫⁻ p,F (z,p)
        ∂spectralEigenlineMatrixKernel (openPointwiseSpectralMatrixKernel i) i z := by
  let : IsMarkovKernel (openPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_openPointwiseSpectralMatrixKernel hW hℓ i
  have hL : Measurable (fun p : ℂ × BandMatrix W ℓ ↦ F (p.1,jointEigenlineMatrixMark i p)) :=
    hF.comp (measurable_fst.prodMk (measurable_jointEigenlineMatrixMark i))
  rw [lintegral_openPointwiseSpectralMatrixKernel hW hℓ i hL]
  simp_rw [lintegral_spectralEigenlineMatrixKernel (openPointwiseSpectralMatrixKernel i) i _ hF]

theorem ae_ringPointwiseSpectralEigenlineMark (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ) :
    ∀ᵐ A ∂ringPointwiseSpectralMatrixKernel i z,
      let P := pinnedAdjugateEigenlinePair i (A-z • 1)
      IsRightLineMark A z P.1 ∧ IsRightLineMark Aᴴ (conj z) P.2 :=
  (ae_ringPointwiseSpectralMatrixKernel_regular hW hℓ i z).mono fun A hA ↦
    isRight_and_left_lineMark_pinnedAdjugateEigenlinePair_of_regular A z i hA

theorem ae_openPointwiseSpectralEigenlineMark (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ) :
    ∀ᵐ A ∂openPointwiseSpectralMatrixKernel i z,
      let P := pinnedAdjugateEigenlinePair i (A-z • 1)
      IsRightLineMark A z P.1 ∧ IsRightLineMark Aᴴ (conj z) P.2 :=
  (ae_openPointwiseSpectralMatrixKernel_regular hW hℓ i z).mono fun A hA ↦
    isRight_and_left_lineMark_pinnedAdjugateEigenlinePair_of_regular A z i hA

end NHBandPoisson
