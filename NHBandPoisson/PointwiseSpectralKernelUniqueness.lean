module

public import NHBandPoisson.PointwiseSpectralSupport
public import Mathlib.Probability.Kernel.CompProdEqIff

/-! The exact diagonal slice gives a version of the spectral conditional
matrix law obtained by weighting the row-pinning measure. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_spectralMatrixKernel_eq_of_lintegral
    {K L : Kernel ℂ (BandMatrix W ℓ)} [IsMarkovKernel K] [IsMarkovKernel L]
    {d : ℂ → ℝ≥0∞} (hd : Measurable d) (hPos : ∀ z,d z≠0) (hFin : (∫⁻ z,d z)≠⊤)
    (h : ∀ {H : ℂ × BandMatrix W ℓ → ℝ≥0∞}, Measurable H →
      (∫⁻ z,d z*∫⁻ A,H (z,A) ∂K z)=∫⁻ z,d z*∫⁻ A,H (z,A) ∂L z) :
    K=ᵐ[(volume : Measure ℂ)] L := by
  let μ := (volume : Measure ℂ).withDensity d
  let : IsFiniteMeasure μ := ⟨by
    change (volume.withDensity d) Set.univ<⊤
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hFin.lt_top⟩
  have hComp : μ ⊗ₘ K=μ ⊗ₘ L := by
    apply Measure.ext_of_lintegral
    intro H hH
    rw [Measure.lintegral_compProd hH,Measure.lintegral_compProd hH]
    change (∫⁻ z, (∫⁻ A,H (z,A) ∂K z) ∂volume.withDensity d)=
      ∫⁻ z, (∫⁻ A,H (z,A) ∂L z) ∂volume.withDensity d
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hH.lintegral_kernel_prod_right',
      lintegral_withDensity_eq_lintegral_mul _ hd hH.lintegral_kernel_prod_right']
    exact h hH
  let : MeasurableSpace.CountablyGenerated (BandMatrix W ℓ) := by
    change MeasurableSpace.CountablyGenerated (Site W ℓ → Site W ℓ → ℂ)
    exact BorelSpace.countablyGenerated
  have hAE : K=ᵐ[μ] L := Kernel.ae_eq_of_compProd_eq hComp
  filter_upwards [(ae_withDensity_iff hd).mp hAE] with z he
  exact he (hPos z)

theorem ae_ringPointwiseSpectralMatrixKernel_eq (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    ringPointwiseSpectralMatrixKernel i=ᵐ[(volume : Measure ℂ)]
      boxSpectralMatrixKernel (W:=W) Adjacent := by
  let : IsMarkovKernel (ringPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_ringPointwiseSpectralMatrixKernel hW hℓ i
  have hd : Measurable (finiteRingDensity W ℓ) := (measurable_gaussianSpectrumDensity _ _).const_mul _
  have hFin : (∫⁻ z,finiteRingDensity W ℓ z)≠⊤ := by
    have he := lintegral_finiteRingDensity_mul_test_eq hW (by omega : 0<ℓ) (fun _ ↦ 1) measurable_const
    simp only [mul_one,lintegral_const,one_mul] at he
    rw [he]
    have hN : ((W*ℓ:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast (Nat.mul_pos hW (by omega : 0<ℓ)).ne'
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN)
      (measure_ne_top (expectedSpectrum (matrixLaw W ℓ)) _)
  refine ae_spectralMatrixKernel_eq_of_lintegral hd (fun z ↦ ?_) hFin (fun {_} hH ↦ ?_)
  · rw [← pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ i]
    exact (ringPinnedDiagonalSlicePartition_pos hW hℓ i z).ne'
  · exact (lintegral_ringPointwiseSpectralMatrixKernel hW hℓ i hH).symm.trans
      (lintegral_ringSpectralMatrixKernel hW hℓ hH)

theorem ae_openPointwiseSpectralMatrixKernel_eq (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) :
    openPointwiseSpectralMatrixKernel i=ᵐ[(volume : Measure ℂ)]
      boxSpectralMatrixKernel (W:=W) OpenAdjacent := by
  let : IsMarkovKernel (openPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_openPointwiseSpectralMatrixKernel hW hℓ i
  have hd : Measurable (finiteOpenDensity W ℓ) := (measurable_gaussianSpectrumDensity _ _).const_mul _
  have hFin : (∫⁻ z,finiteOpenDensity W ℓ z)≠⊤ := by
    have he := lintegral_finiteOpenDensity_mul_test_eq hW hℓ (fun _ ↦ 1) measurable_const
    simp only [mul_one,lintegral_const,one_mul] at he
    rw [he]
    have hN : ((W*ℓ:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast (Nat.mul_pos hW hℓ).ne'
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN)
      (measure_ne_top (expectedSpectrum (openMatrixLaw W ℓ)) _)
  refine ae_spectralMatrixKernel_eq_of_lintegral hd (fun z ↦ (finiteOpenDensity_pos hW hℓ z).ne') hFin ?_
  intro H hH
  exact (lintegral_openPointwiseSpectralMatrixKernel hW hℓ i hH).symm.trans
    (lintegral_openSpectralMatrixKernel hW hℓ hH)

theorem ae_ringSigma_eq_weighted_pointwiseKernel (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    ∀ᵐ z : ℂ ∂volume,
      boxSigma (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) z=
        finiteRingDensity W ℓ z • (ringPointwiseSpectralMatrixKernel i z).withDensity
          (fun A ↦ boxTotalSpectralMark Adjacent A z) := by
  filter_upwards [ae_ringSigma_eq_weighted_kernel hW hℓ,
    ae_ringPointwiseSpectralMatrixKernel_eq hW hℓ i] with z h he
  rw [show ringPointwiseSpectralMatrixKernel i z=boxSpectralMatrixKernel Adjacent z from he]
  exact h

theorem ae_openSigma_eq_weighted_pointwiseKernel (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) :
    ∀ᵐ z : ℂ ∂volume,
      boxSigma (fun p : Site W ℓ × Site W ℓ ↦ OpenAdjacent p.1.1 p.2.1) z=
        finiteOpenDensity W ℓ z • (openPointwiseSpectralMatrixKernel i z).withDensity
          (fun A ↦ boxTotalSpectralMark OpenAdjacent A z) := by
  filter_upwards [ae_openSigma_eq_weighted_kernel hW hℓ,
    ae_openPointwiseSpectralMatrixKernel_eq hW hℓ i] with z h he
  rw [show openPointwiseSpectralMatrixKernel i z=boxSpectralMatrixKernel OpenAdjacent z from he]
  exact h

end NHBandPoisson
