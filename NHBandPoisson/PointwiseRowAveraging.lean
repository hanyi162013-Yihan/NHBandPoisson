module

public import NHBandPoisson.PointwiseWeightedSpectralSlice

/-! Pointwise row averaging for marks of the full matrix and both
eigenlines, and exact recovery of the unweighted matrix law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem lintegral_boxMarkedDensity_eq_pointwiseJointLaw
    (R : Fin ℓ→Fin ℓ→Prop) [DecidableRel R]
    (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K] (i : Site W ℓ) (z : ℂ) (d : ℝ≥0∞)
    (hEq : boxSigma (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) z=
      d • (K z).withDensity (fun A ↦ boxTotalSpectralMark R A z))
    {H : ℂ × TwoLineMatrixMark W ℓ→ℝ≥0∞} (hH : Measurable H) :
    boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1)
        (fun p ↦ H (p.1,jointEigenlineMatrixMark i p)) z=
      d*(∫⁻ p,boxTotalSpectralMark R p.2 z*H (z,p) ∂spectralEigenlineMatrixKernel K i z) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let T (p : ℂ × BandMatrix W ℓ) := (p.1,jointEigenlineMatrixMark i p)
  let G (p : ℂ × BandMatrix W ℓ) := boxTotalSpectralMark R p.2 p.1
  let V (p : ℂ × TwoLineMatrixMark W ℓ) : ℂ × BandMatrix W ℓ := (p.1,p.2.2)
  let F (p : ℂ × TwoLineMatrixMark W ℓ) := G (V p)*H p
  have hT : Measurable T := measurable_fst.prodMk (measurable_jointEigenlineMatrixMark i)
  have hG : Measurable G := measurable_boxTotalSpectralMark R
  have hV : Measurable V := measurable_fst.prodMk measurable_snd.snd
  have hF : Measurable F := (hG.comp hV).mul hH
  have hL : Measurable (H ∘ T) := hH.comp hT
  have hZ : Measurable (fun A : BandMatrix W ℓ ↦ (z,A)) := measurable_const.prodMk measurable_id
  have hΓ : Measurable (fun A : BandMatrix W ℓ ↦ G (z,A)) := hG.comp hZ
  have hLz : Measurable (fun A : BandMatrix W ℓ ↦ (H ∘ T) (z,A)) := hL.comp hZ
  change boxMarkedDensity P (H ∘ T) z=d*(∫⁻ p,F (z,p) ∂spectralEigenlineMatrixKernel K i z)
  rw [← lintegral_boxSigma P z hL,hEq,lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_withDensity_eq_lintegral_mul _ hΓ hLz]
  exact congrArg (fun r : ℝ≥0∞ ↦ d*r) (lintegral_spectralEigenlineMatrixKernel K i z hF)

theorem ringPointwiseJointRowAveraging (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ)
    {H : ℂ × TwoLineMatrixMark W ℓ→ℝ≥0∞} (hH : Measurable H) :
    boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1)
        (fun p ↦ H (p.1,jointEigenlineMatrixMark i p)) z=
      finiteRingDensity W ℓ z*(∫⁻ p,boxTotalSpectralMark Adjacent p.2 z*H (z,p)
        ∂spectralEigenlineMatrixKernel (ringPointwiseSpectralMatrixKernel i) i z) := by
  let : IsMarkovKernel (ringPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_ringPointwiseSpectralMatrixKernel hW hℓ i
  exact lintegral_boxMarkedDensity_eq_pointwiseJointLaw Adjacent _ i z _
    (ringSigma_eq_weighted_pointwiseKernel hW hℓ i z) hH

theorem openPointwiseJointRowAveraging (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ)
    {H : ℂ × TwoLineMatrixMark W ℓ→ℝ≥0∞} (hH : Measurable H) :
    boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ OpenAdjacent p.1.1 p.2.1)
        (fun p ↦ H (p.1,jointEigenlineMatrixMark i p)) z=
      finiteOpenDensity W ℓ z*(∫⁻ p,boxTotalSpectralMark OpenAdjacent p.2 z*H (z,p)
        ∂spectralEigenlineMatrixKernel (openPointwiseSpectralMatrixKernel i) i z) := by
  let : IsMarkovKernel (openPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_openPointwiseSpectralMatrixKernel hW hℓ i
  exact lintegral_boxMarkedDensity_eq_pointwiseJointLaw OpenAdjacent _ i z _
    (openSigma_eq_weighted_pointwiseKernel hW hℓ i z) hH

private theorem boxUnmarkedSpectralSlice_eq_of_weighted
    (R : Fin ℓ→Fin ℓ→Prop) [DecidableRel R] (hW : 0<W) (hR : ∀ b,R b b)
    (i : Site W ℓ) (z : ℂ) (μ : Measure (BandMatrix W ℓ)) (d : ℝ≥0∞)
    (hReg : ∀ᵐ A ∂μ,(z,A)∈boxSpectralRegularSet W ℓ)
    (hEq : boxSigma (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) z=
      d • μ.withDensity (fun A ↦ boxTotalSpectralMark R A z)) :
    boxUnmarkedSpectralSlice R z=d • μ := by
  let G (p : ℂ × BandMatrix W ℓ) := boxTotalSpectralMark R p.2 p.1
  let Γ (A : BandMatrix W ℓ) := G (z,A)
  have hG : Measurable G := measurable_boxTotalSpectralMark R
  have hZ : Measurable (fun A : BandMatrix W ℓ ↦ (z,A)) := measurable_const.prodMk measurable_id
  have hΓ : Measurable Γ := hG.comp hZ
  have hInv : (Γ*Γ⁻¹)=ᵐ[μ] (1 : BandMatrix W ℓ→ℝ≥0∞) := by
    filter_upwards [hReg] with A hA
    change Γ A*(Γ A)⁻¹=1
    exact ENNReal.mul_inv_cancel (boxTotalSpectralMark_ne_zero_of_regular R hW hR A z i hA)
      (boxTotalSpectralMark_ne_top R A z)
  unfold boxUnmarkedSpectralSlice
  rw [hEq]
  change (d • μ.withDensity Γ).withDensity Γ⁻¹=d • μ
  rw [withDensity_smul_measure,← withDensity_mul _ hΓ hΓ.inv,withDensity_congr_ae hInv,withDensity_one]

theorem ringUnmarkedSpectralSlice_eq (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ) :
    boxUnmarkedSpectralSlice Adjacent z=finiteRingDensity W ℓ z • ringPointwiseSpectralMatrixKernel i z :=
  boxUnmarkedSpectralSlice_eq_of_weighted Adjacent hW (fun _ ↦ Or.inl rfl) i z _ _
    (ae_ringPointwiseSpectralMatrixKernel_regular hW hℓ i z) (ringSigma_eq_weighted_pointwiseKernel hW hℓ i z)

theorem openUnmarkedSpectralSlice_eq (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ) :
    boxUnmarkedSpectralSlice OpenAdjacent z=finiteOpenDensity W ℓ z • openPointwiseSpectralMatrixKernel i z :=
  boxUnmarkedSpectralSlice_eq_of_weighted OpenAdjacent hW (fun _ ↦ Or.inl rfl) i z _ _
    (ae_openPointwiseSpectralMatrixKernel_regular hW hℓ i z) (openSigma_eq_weighted_pointwiseKernel hW hℓ i z)

private theorem pointwiseKernel_eq_rowKernel_of_unmarked
    (R : Fin ℓ→Fin ℓ→Prop) [DecidableRel R]
    (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K] (d : ℂ→ℝ≥0∞)
    (h₀ : ∀ z,d z≠0) (h₁ : ∀ z,d z≠⊤)
    (h : ∀ z,boxUnmarkedSpectralSlice R z=d z • K z) :
    K=boxSpectralMatrixKernel R := by
  ext z S hS
  have hMass : boxUnmarkedSpectralSlice (W:=W) R z Set.univ=d z := by
    rw [h z,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  have he := congrArg (fun μ : Measure (BandMatrix W ℓ) ↦ μ S)
    ((h z).symm.trans (boxUnmarkedSpectralSlice_eq_smul_kernel R z hMass (h₀ z) (h₁ z)))
  exact (ENNReal.mul_right_inj (h₀ z) (h₁ z)).mp he

theorem ringPointwiseSpectralMatrixKernel_eq_rowKernel (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    ringPointwiseSpectralMatrixKernel i=boxSpectralMatrixKernel Adjacent := by
  let : IsMarkovKernel (ringPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_ringPointwiseSpectralMatrixKernel hW hℓ i
  refine pointwiseKernel_eq_rowKernel_of_unmarked Adjacent _ _ (fun z ↦ ?_)
    (finiteRingDensity_ne_top hW (by omega)) (ringUnmarkedSpectralSlice_eq hW hℓ i)
  rw [← pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ i]
  exact (ringPinnedDiagonalSlicePartition_pos hW hℓ i z).ne'

theorem openPointwiseSpectralMatrixKernel_eq_rowKernel (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) :
    openPointwiseSpectralMatrixKernel i=boxSpectralMatrixKernel OpenAdjacent := by
  let : IsMarkovKernel (openPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_openPointwiseSpectralMatrixKernel hW hℓ i
  exact pointwiseKernel_eq_rowKernel_of_unmarked OpenAdjacent _ _ (fun z ↦ (finiteOpenDensity_pos hW hℓ z).ne')
    (finiteOpenDensity_ne_top hW hℓ) (openUnmarkedSpectralSlice_eq hW hℓ i)

end NHBandPoisson
