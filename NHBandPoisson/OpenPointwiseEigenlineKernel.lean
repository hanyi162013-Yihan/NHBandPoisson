module

public import NHBandPoisson.OpenPointwiseProfileLaw
public import NHBandPoisson.PinnedLineKernel

/-! Pointwise whole-eigenline law for the open chain, including its
actual joint counting intensity. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

noncomputable def openPinnedLineSliceDensity (m n : ℕ) (p : ℂ × FreeBlockChart m n) : ℝ≥0∞ :=
  separatedProfileRadialWeight p.2 * openRightUnmarkedLogWeight m n p.1 (separatedLogMassProfile p.2)

theorem measurable_openPinnedLineSliceDensity (m n : ℕ) : Measurable (openPinnedLineSliceDensity m n) := by
  let T (p : ℂ × FreeBlockChart m n) : ℂ × (Fin n → ℝ) := (p.1,separatedLogMassProfile p.2)
  have hT : Measurable T := measurable_fst.prodMk
    ((measurable_separatedLogMassProfile m n).comp measurable_snd)
  let K (p : ℂ × (Fin n → ℝ)) := openRightUnmarkedLogWeight m n p.1 p.2
  have hK : Measurable K := measurable_openRightUnmarkedLogWeight m n
  have hM : Measurable (K ∘ T) := hK.comp hT
  exact ((measurable_separatedProfileRadialWeight m n).comp measurable_snd).mul hM

theorem lintegral_openPinnedLineSliceDensity_profile (m n : ℕ) (z : ℂ)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, openPinnedLineSliceDensity m n (z,p) * F (separatedLogMassProfile p)) =
      pinnedChartMassConstantWidth m n * ∫⁻ y, openRightUnmarkedLogWeight m n z y * F y := by
  let T (y : Fin n → ℝ) : ℂ × (Fin n → ℝ) := (z,y)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  let K (p : ℂ × (Fin n → ℝ)) := openRightUnmarkedLogWeight m n p.1 p.2
  have hK : Measurable K := measurable_openRightUnmarkedLogWeight m n
  have hm : Measurable (K ∘ T) := hK.comp hT
  have h : Measurable (fun y : Fin n → ℝ ↦ openRightUnmarkedLogWeight m n z y * F y) := hm.mul hF
  simpa only [openPinnedLineSliceDensity, mul_assoc] using lintegral_separatedProfile_radial_volume m n h

theorem openPinnedLineSlicePartition_eq (m n : ℕ) (z : ℂ) :
    densityPartition volume (openPinnedLineSliceDensity m n) z =
      pinnedChartMassConstantWidth m n * openPinnedProfilePartition m n z := by
  simpa only [mul_one, openPinnedProfilePartition, densityPartition] using
    (lintegral_openPinnedLineSliceDensity_profile m n z (measurable_const (a := (1 : ℝ≥0∞))))

noncomputable def openPinnedLineChartLaw (m n : ℕ) : Kernel ℂ (FreeBlockChart m n) :=
  ⟨normalizedDensityMeasure volume (openPinnedLineSliceDensity m n) 0,
    measurable_normalizedDensityMeasure (measurable_openPinnedLineSliceDensity m n) 0⟩

private theorem isMarkovKernel_openPinnedLineChartLaw (m n : ℕ) :
    IsMarkovKernel (openPinnedLineChartLaw m n) := by
  constructor
  intro z
  exact isProbabilityMeasure_normalizedDensityMeasure _ (by
    rw [openPinnedLineSlicePartition_eq]
    exact ENNReal.mul_ne_top (pinnedChartMassConstantWidth_ne_top m n) (openPinnedProfilePartition_pos_ne_top m n z).2)

/-- Right eigenline law at a prescribed spectral parameter. -/
noncomputable def openRightPointwiseEigenlineKernel (m n : ℕ) : Kernel ℂ (BandMatrix (m + 1) (n + 1)) :=
  (openPinnedLineChartLaw m n).map freeBlockChartLine

theorem isMarkovKernel_openRightPointwiseEigenlineKernel (m n : ℕ) :
    IsMarkovKernel (openRightPointwiseEigenlineKernel m n) := by
  let : IsMarkovKernel (openPinnedLineChartLaw m n) := isMarkovKernel_openPinnedLineChartLaw m n
  unfold openRightPointwiseEigenlineKernel
  exact Kernel.IsMarkovKernel.map (openPinnedLineChartLaw m n) measurable_freeBlockChartLine

theorem lintegral_openPinnedLineChartLaw_profile (m n : ℕ) (z : ℂ)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F (separatedLogMassProfile q) ∂openPinnedLineChartLaw m n z) =
      ∫⁻ y, F y ∂openPinnedLogProfileLaw m n z := by
  have hZ := (openPinnedProfilePartition_pos_ne_top m n z).1.ne'
  have hC := pinnedChartMassConstantWidth_ne_zero m n
  have hP : densityPartition volume (openPinnedLineSliceDensity m n) z ≠ 0 := by
    rw [openPinnedLineSlicePartition_eq]
    exact mul_ne_zero hC hZ
  change (∫⁻ q, F (separatedLogMassProfile q) ∂normalizedDensityMeasure volume
    (openPinnedLineSliceDensity m n) 0 z) = _
  have hFc : Measurable (fun q : FreeBlockChart m n ↦ F (separatedLogMassProfile q)) :=
    hF.comp (measurable_separatedLogMassProfile m n)
  rw [lintegral_normalizedDensityMeasure _ (measurable_openPinnedLineSliceDensity m n) hP hFc,
    lintegral_openPinnedLineSliceDensity_profile m n z hF, openPinnedLineSlicePartition_eq,
    openPinnedLogProfileLaw, lintegral_normalizedDensityMeasure _ (measurable_openRightUnmarkedLogWeight m n) hZ hF,
    ENNReal.mul_inv, mul_assoc, mul_left_comm (openPinnedProfilePartition m n z)⁻¹,
    ← mul_assoc, ENNReal.inv_mul_cancel hC (pinnedChartMassConstantWidth_ne_top m n), one_mul]
  · rfl
  · exact Or.inl hC
  · exact Or.inr hZ

noncomputable def openRightEigenpairCountingMeasure (W ℓ : ℕ) : Measure (EigenpairMark W ℓ) :=
  ∑ j : Fin (Fintype.card (Site W ℓ)), (openMatrixLaw W ℓ).map (indexedRightEigenpair j)

private theorem lintegral_openRightEigenpairCountingMeasure (W ℓ : ℕ)
    {F : EigenpairMark W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂openRightEigenpairCountingMeasure W ℓ) =
      ∫⁻ A,∑ j : Fin (Fintype.card (Site W ℓ)), F (indexedRightEigenpair j A) ∂openMatrixLaw W ℓ := by
  have hM (j : Fin (Fintype.card (Site W ℓ))) : Measurable (fun A ↦ F (indexedRightEigenpair j A)) :=
    hF.comp (measurable_indexedRightEigenpair j)
  rw [openRightEigenpairCountingMeasure,lintegral_finsetSum_measure,lintegral_finsetSum _ (fun j _ ↦ hM j)]
  exact Finset.sum_congr rfl fun j _ ↦ lintegral_map hF (measurable_indexedRightEigenpair j)

set_option maxHeartbeats 1800000 in
theorem lintegral_openCountingMeasure_pinnedLineSliceDensity (m n : ℕ)
    {F : EigenpairMark (m+1) (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂openRightEigenpairCountingMeasure (m+1) (n+1)) =
      ∫⁻ z : ℂ,∫⁻ q,openPinnedLineSliceDensity m n (z,q)*F (z,freeBlockChartLine q) := by
  let i : Site (m+1) (n+1) := (0,0)
  let E := spectralFreeBlockChart m n
  let H (p : ℂ × FreeBlockChart m n) := openPinnedLineSliceDensity m n p*F (p.1,freeBlockChartLine p.2)
  let G (x : BandVector (m+1) (n+1)) := F (x i,freeBlockChartLine (E x).2)
  have hG : Measurable G :=
    hF.comp ((measurable_pi_apply i).prodMk
      (measurable_freeBlockChartLine.comp (measurable_snd.comp E.measurable)))
  have hH : Measurable H := (measurable_openPinnedLineSliceDensity m n).mul
    (hF.comp (measurable_fst.prodMk (measurable_freeBlockChartLine.comp measurable_snd)))
  have hW : 0<m+1 := Nat.succ_pos _
  rw [lintegral_openRightEigenpairCountingMeasure _ _ hF]
  have hAe : ∀ᵐ A ∂openMatrixLaw (m+1) (n+1), ∀ j : Fin (Fintype.card (Site (m+1) (n+1))),
      F (indexedRightEigenpair j A) = G (pinnedCoordinates i (indexedRightEigenpair j A)) := by
    filter_upwards [ae_openCharpoly_separable (ℓ := n+1) hW,
      ae_open_unit_rightEigenpair_coords_ne_zero (ℓ := n+1) hW] with A hS hNZ j
    obtain ⟨v,hv,hE,hP⟩ := orderedRightLine_spec hS j
    have hi := hNZ _ v hv hE i
    change F (orderedEigenvalues A j,orderedRightLine A j) =
      G (pinnedCoordinates i (orderedEigenvalues A j,orderedRightLine A j))
    rw [hP]
    dsimp only [G]
    rw [pinnedCoordinates_at_pin,freeBlockChartLine,freeBlockChartVector_spectralFreeBlockChart,
      pinnedVector_of_coordinates _ _ hi,lineProjector_unitLineRepresentative_smul hv (inv_ne_zero hi)]
  have hChart := lintegral_open_matrixMarkedPinnedDensity hW i (H := fun p ↦ G p.2)
    (hG.comp measurable_snd)
  rw [lintegral_congr_ae (hAe.mono fun A hA ↦ Finset.sum_congr rfl (fun j _ ↦ hA j)),hChart]
  have hPoint (x : BandVector (m+1) (n+1)) (hx : x∈pinnedDomain i) :
      (∫⁻ b,pinnedIntensityWeight (assembleOpenOffDiagonal b) i x*G x ∂offDiagonalLaw (m+1) (n+1)) =
        H (E x) := by
    have hF₀ : Measurable (fun b : OffDiagonalEntry (m+1) (n+1) → ℂ ↦
        pinnedIntensityWeight (assembleOpenOffDiagonal b) i x) := by
      let T (b : OffDiagonalEntry (m+1) (n+1) → ℂ) := (assembleOpenOffDiagonal b,x)
      have hT : Measurable T :=
        (continuous_assembleOpenOffDiagonal (m+1) (n+1)).measurable.prodMk measurable_const
      change Measurable ((fun p : BandMatrix (m+1) (n+1) × BandVector (m+1) (n+1) ↦
        pinnedIntensityWeight p.1 i p.2) ∘ T)
      exact (measurable_pinnedIntensityWeight i).comp hT
    rw [lintegral_mul_const _ hF₀,openPinnedIntensityWeight_eq_gaussianRegression hW i hx]
    change (openProjectiveActionWeight (pinnedVector i x) (x i)*expectedOpenPinnedSquaredJacobian i x)*G x=_
    rw [openProjectiveWeight_expectedJacobian_eq_logWeight m n i x hx]
    have hR : separatedProfileRadialWeight (E x).2 =
        ∏ a, (ENNReal.ofReal (blockMass (pinnedVector i x) a^(m+1)))⁻¹ :=
      separatedProfileRadialWeight_eq m n x
    have hL : separatedLogMassProfile (E x).2=logMassProfile (pinnedVector i x) :=
      separatedLogMassProfile_eq m n x
    have hZ : (E x).1=x i := spectralFreeBlockChart_fst m n x
    dsimp only [H,openPinnedLineSliceDensity,G]
    rw [hR,hL,hZ]
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_pinnedDomain_volume i),
    lintegral_congr_ae ((ae_mem_pinnedDomain_volume i).mono hPoint),
    (measurePreserving_spectralFreeBlockChart m n).lintegral_comp hH]
  exact lintegral_prod _ hH.aemeasurable

theorem lintegral_openCountingMeasure_rightPointwiseEigenlineKernel (m n : ℕ)
    {F : EigenpairMark (m+1) (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂openRightEigenpairCountingMeasure (m+1) (n+1)) =
      ∫⁻ z : ℂ, (((m+1)*(n+1):ℕ):ℝ≥0∞) * finiteOpenDensity (m+1) (n+1) z *
        ∫⁻ P,F (z,P) ∂openRightPointwiseEigenlineKernel m n z := by
  rw [lintegral_openCountingMeasure_pinnedLineSliceDensity m n hF]
  apply lintegral_congr
  intro z
  have hFz : Measurable (fun P ↦ F (z,P)) := hF.comp (measurable_const.prodMk measurable_id)
  have hP : densityPartition volume (openPinnedLineSliceDensity m n) z ≠ ⊤ := by
    rw [openPinnedLineSlicePartition_eq]
    exact ENNReal.mul_ne_top (pinnedChartMassConstantWidth_ne_top m n)
      (openPinnedProfilePartition_pos_ne_top m n z).2
  rw [openRightPointwiseEigenlineKernel,Kernel.lintegral_map _ measurable_freeBlockChartLine _ hFz]
  have hf : Measurable (fun q : FreeBlockChart m n ↦ F (z,freeBlockChartLine q)) :=
    hFz.comp measurable_freeBlockChartLine
  have he := lintegral_density_eq_partition_mul (0 : FreeBlockChart m n)
    (measurable_openPinnedLineSliceDensity m n) hP hf
  change (∫⁻ q,openPinnedLineSliceDensity m n (z,q)*F (z,freeBlockChartLine q)) =
    (((m+1)*(n+1):ℕ):ℝ≥0∞)*finiteOpenDensity (m+1) (n+1) z *
      ∫⁻ q,F (z,freeBlockChartLine q) ∂openPinnedLineChartLaw m n z
  rw [he,openPinnedLineSlicePartition_eq]
  have hD := openKacRiceDensity_eq_profilePartition m n z
  rw [openKacRiceDensity_eq_finiteOpenDensity (Nat.succ_pos m) (Nat.succ_pos n)] at hD
  have hN : (((m+1)*(n+1):ℕ):ℝ≥0∞)≠0 := by positivity
  have hNt : (((m+1)*(n+1):ℕ):ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top _
  rw [hD]
  simp only [← mul_assoc,ENNReal.mul_inv_cancel hN hNt,one_mul]
  rfl

end NHBandPoisson
