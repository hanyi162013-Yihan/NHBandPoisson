module

public import NHBandPoisson.PointwiseSpectralKernelShift

/-! Gaussian genericity holds on every prescribed-eigenvalue slice,
including the nonvanishing principal cofactors that identify both lines. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem separable_charpoly_add_smul_iff (A : BandMatrix W ℓ) (z : ℂ) :
    (A+z • 1).charpoly.Separable ↔ A.charpoly.Separable := by
  rw [← Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero (IsAlgClosed.splits _),
    roots_charpoly_add_scalar,Multiset.nodup_map_iff_of_injective (fun a b h ↦ add_right_cancel h)]
  exact Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero (IsAlgClosed.splits _)

theorem mem_boxSpectralRegularSet_shift_iff (A : BandMatrix W ℓ) (z : ℂ) :
    (z,A)∈boxSpectralRegularSet W ℓ ↔ (0,A-z • 1)∈boxSpectralRegularSet W ℓ := by
  let B := shiftedBandMatrix A z
  have hA : B+z • 1=A := sub_add_cancel ..
  have hSep : A.charpoly.Separable ↔ B.charpoly.Separable := hA ▸ separable_charpoly_add_smul_iff B z
  have hR : A.charpoly.eval z=0 ↔ B.charpoly.eval 0=0 := by
    rw [eval_charpoly_eq_det_neg_shifted A z,eval_charpoly_eq_det_neg_shifted B 0]
    simp only [B,shiftedBandMatrix,zero_smul,sub_zero]
  have hM (i : Site W ℓ) : (principalMinor A i).charpoly.eval z≠0 ↔ (principalMinor B i).charpoly.eval 0≠0 := by
    rw [eval_principalMinor_charpoly_ne_zero_iff,eval_principalMinor_charpoly_ne_zero_iff]
    simp only [B,shiftedBandMatrix,zero_smul,sub_zero]
  change (A.charpoly.Separable ∧ A.charpoly.eval z=0 ∧ ∀ i,(principalMinor A i).charpoly.eval z≠0) ↔
    (B.charpoly.Separable ∧ B.charpoly.eval 0=0 ∧ ∀ i,(principalMinor B i).charpoly.eval 0≠0)
  simp only [hSep,hR,hM]

private theorem ae_spectralKernel_regular_of_disintegration
    (μ : Measure (BandMatrix W ℓ)) (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K]
    {d : ℂ → ℝ≥0∞} (hd : Measurable d) (hPos : ∀ z,d z≠0)
    (hS : ∀ᵐ A ∂μ,A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ,∀ i,IsCoprime A.charpoly (principalMinor A i).charpoly)
    (h : ∀ {H : ℂ × BandMatrix W ℓ → ℝ≥0∞}, Measurable H →
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂μ)=
        ∫⁻ z,d z*∫⁻ A,H (z,A) ∂K z) :
    ∀ᵐ z : ℂ ∂volume,∀ᵐ A ∂K z,(z,A)∈boxSpectralRegularSet W ℓ := by
  let S := boxSpectralRegularSet W ℓ
  let H : ℂ × BandMatrix W ℓ → ℝ≥0∞ := Sᶜ.indicator 1
  have hH : Measurable H := measurable_const.indicator (measurableSet_boxSpectralRegularSet W ℓ).compl
  have hI : (∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂μ)=0 := by
    have hAE : ∀ᵐ A ∂μ,(∑ j,H (orderedEigenvalues A j,A))=0 := by
      filter_upwards [hS,hC] with A hA hCA
      have hJ (j : Fin (Fintype.card (Site W ℓ))) : H (orderedEigenvalues A j,A)=0 := by
        apply Set.indicator_of_notMem
        exact fun hn ↦ hn (mem_boxSpectralRegularSet_orderedEigenvalues A hA hCA j)
      simp only [hJ,Finset.sum_const_zero]
    rw [lintegral_congr_ae hAE,lintegral_zero]
  have hL : (∫⁻ z,d z*∫⁻ A,H (z,A) ∂K z)=0 := by
    rw [← h hH,hI,mul_zero]
  have hD : Measurable (fun z ↦ d z*∫⁻ A,H (z,A) ∂K z) := hd.mul hH.lintegral_kernel_prod_right'
  filter_upwards [(lintegral_eq_zero_iff hD).mp hL] with z hZ
  have hJ : (∫⁻ A,H (z,A) ∂K z)=0 := (mul_eq_zero.mp hZ).resolve_left (hPos z)
  let T (A : BandMatrix W ℓ) : ℂ × BandMatrix W ℓ := (z,A)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hHz : Measurable (fun A : BandMatrix W ℓ ↦ H (z,A)) := hH.comp hT
  filter_upwards [(lintegral_eq_zero_iff hHz).mp hJ] with A hA
  by_contra hn
  exact one_ne_zero ((Set.indicator_of_mem (show (z,A)∈Sᶜ from hn) _).symm.trans hA)

private theorem pinnedDiagonalMatrixKernel_regular_of_ae (hW : 0<W)
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤)
    (hPos : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠0)
    (hAE : ∀ᵐ z : ℂ ∂volume,∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z,(z,A)∈boxSpectralRegularSet W ℓ)
    (z : ℂ) :
    ∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z,(z,A)∈boxSpectralRegularSet W ℓ := by
  let T (A : BandMatrix W ℓ) : ℂ × BandMatrix W ℓ := (0,A)
  let S := T ⁻¹' boxSpectralRegularSet W ℓ
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hS : MeasurableSet S := hT (measurableSet_boxSpectralRegularSet W ℓ)
  obtain ⟨w,hw⟩ := hAE.exists
  have hShift (y : ℂ) (A : BandMatrix W ℓ) : (y,A)∈boxSpectralRegularSet W ℓ ↔ A-y • 1∈S :=
    mem_boxSpectralRegularSet_shift_iff A y
  have hW₀ : ∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i w,A-w • 1∈S :=
    hw.mono fun A hA ↦ (hShift w A).mp hA
  have hK₀ := (ae_pinnedDiagonalMatrixKernel_shift_iff hW O hO i hTop hPos w hS).mp hW₀
  have hz := (ae_pinnedDiagonalMatrixKernel_shift_iff hW O hO i hTop hPos z hS).mpr hK₀
  exact hz.mono fun A hA ↦ (hShift z A).mpr hA

theorem ae_ringPointwiseSpectralMatrixKernel_regular (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ) :
    ∀ᵐ A ∂ringPointwiseSpectralMatrixKernel i z,(z,A)∈boxSpectralRegularSet W ℓ := by
  let K := ringPointwiseSpectralMatrixKernel i
  let : IsMarkovKernel K := isMarkovKernel_ringPointwiseSpectralMatrixKernel hW hℓ i
  have hPos := fun w ↦ (ringPinnedDiagonalSlicePartition_pos hW hℓ i w).ne'
  have hD (w : ℂ) : finiteRingDensity W ℓ w≠0 := by
    rw [← pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ i]
    exact hPos w
  have hd : Measurable (finiteRingDensity W ℓ) := (measurable_gaussianSpectrumDensity _ _).const_mul _
  have hAE := ae_spectralKernel_regular_of_disintegration (matrixLaw W ℓ) K hd hD
    (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
    (lintegral_ringPointwiseSpectralMatrixKernel hW hℓ i)
  exact pinnedDiagonalMatrixKernel_regular_of_ae hW _ _ i
    (ringPinnedDiagonalSlicePartition_ne_top hW hℓ i) hPos hAE z

theorem ae_openPointwiseSpectralMatrixKernel_regular (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ) :
    ∀ᵐ A ∂openPointwiseSpectralMatrixKernel i z,(z,A)∈boxSpectralRegularSet W ℓ := by
  let K := openPointwiseSpectralMatrixKernel i
  let : IsMarkovKernel K := isMarkovKernel_openPointwiseSpectralMatrixKernel hW hℓ i
  have hd : Measurable (finiteOpenDensity W ℓ) := (measurable_gaussianSpectrumDensity _ _).const_mul _
  have hAE := ae_spectralKernel_regular_of_disintegration (openMatrixLaw W ℓ) K hd
    (fun w ↦ (finiteOpenDensity_pos hW hℓ w).ne') (ae_openCharpoly_separable hW)
    (ae_openCharpoly_coprime_principalMinors hW) (lintegral_openPointwiseSpectralMatrixKernel hW hℓ i)
  exact pinnedDiagonalMatrixKernel_regular_of_ae hW _ _ i
    (openPinnedDiagonalSlicePartition_ne_top hW hℓ i)
    (fun w ↦ (openPinnedDiagonalSlicePartition_pos hW hℓ i w).ne') hAE z

end NHBandPoisson
