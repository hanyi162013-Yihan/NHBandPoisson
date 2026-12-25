module

public import NHBandPoisson.ExpandedPathLocalizationProfile
public import NHBandPoisson.OpenLineLocalization

/-! Lifting the improved threshold estimate to the actual conditional
open-chain left and right eigenlines at every prescribed energy. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {m n : ℕ}

/-- The unit line has at least `1-ε` of its squared norm in an ordinary interval
of at most `C W (W+1) ε⁻² log²(2/ε)` sites. -/
def openThresholdLocalizedLineMarks (W ℓ : ℕ) (C ε : ℝ) : Set (BandMatrix W ℓ) :=
  {P | ∃ (a : ℕ) (L : ℕ),
    ((openSiteInterval W ℓ a L).card : ℝ) ≤ C * (W : ℝ) * ((W : ℝ) + 1) * Real.log (2 / ε)^2 / ε ^ 2 ∧
    1 - ε ≤ markedSiteMass P (openSiteInterval W ℓ a L)}

theorem measurableSet_openThresholdLocalizedLineMarks (W ℓ : ℕ) (C ε : ℝ) :
    MeasurableSet (openThresholdLocalizedLineMarks W ℓ C ε) := by
  have h : openThresholdLocalizedLineMarks W ℓ C ε = ⋃ a : ℕ, ⋃ L : ℕ,
      {P : BandMatrix W ℓ | ((openSiteInterval W ℓ a L).card : ℝ) ≤
        C * (W : ℝ) * ((W : ℝ) + 1) * Real.log (2 / ε)^2 / ε ^ 2} ∩
      {P | 1 - ε ≤ markedSiteMass P (openSiteInterval W ℓ a L)} := by
    ext P
    simp [openThresholdLocalizedLineMarks]
  rw [h]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro L
  exact (measurableSet_le measurable_const measurable_const).inter
    (measurableSet_le measurable_const (continuous_markedSiteMass _).measurable)

private theorem freeBlockChartLine_mem_openLocalized (p : FreeBlockChart m n)
    (hp : ∀ b, 0 < blockMass (freeBlockChartVector p) b) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2)
    (hgood : separatedLogMassProfile p ∈ openProfileLocalized n (thresholdLocalizationRadius (m + 1) ε) ε) :
    freeBlockChartLine p ∈ openThresholdLocalizedLineMarks (m + 1) (n + 1) 51200000009 ε := by
  obtain ⟨c, hc⟩ := hgood
  let r := 4 * thresholdLocalizationRadius (m + 1) ε
  let a : ℕ := (c.val-r)*(m+1)
  let L := (2 * r + 1) * (m + 1)
  have hlength : (L : ℝ) ≤ 51200000009 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * Real.log (2 / ε)^2 / ε ^ 2 := by
    have h : ((2 * r + 1 : ℕ) : ℝ) ≤ 51200000009 * (((m + 1 : ℕ) : ℝ) + 1) * Real.log (2 / ε)^2 / ε ^ 2 := by
      dsimp [r]
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one, ← mul_assoc, show (2 : ℝ) * 4 = 8 by norm_num] using
        thresholdBlockLength_le (m + 1) hε hε₁
    rw [show (L : ℝ) = ((2 * r + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) from Nat.cast_mul _ _]
    calc
      _ ≤ (51200000009 * (((m + 1 : ℕ) : ℝ) + 1) * Real.log (2 / ε)^2 / ε ^ 2) * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hcard : ((openSiteInterval (m + 1) (n + 1) a L).card : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast card_openSiteInterval_le (m + 1) (n + 1) a L
  refine ⟨a, L, hcard.trans hlength, ?_⟩
  have hshare : normalizedProfileShare (separatedLogMassProfile p) (openBlockBall c r) =
      markedSiteMass (freeBlockChartLine p) (openBlockBall c r ×ˢ Finset.univ) := by
    rw [normalizedProfileShare_eq_sum, markedSiteMass_wholeBlocks]
    exact Finset.sum_congr rfl fun b _ ↦ normalizedProfileBlockMass_eq_freeBlockChartLine p hp b
  change 1 - ε ≤ normalizedProfileShare (separatedLogMassProfile p) (openBlockBall c r) at hc
  rw [hshare] at hc
  refine hc.trans ?_
  simp only [freeBlockChartLine, markedSiteMass_lineProjector]
  exact Finset.sum_le_sum_of_subset_of_nonneg (openBlockBall_sites_subset (m + 1) (n + 1) c r)
    (fun i _ _ ↦ sq_nonneg _)

/-- Localization in the full Kac--Rice right-eigenline kernel at each bulk point. -/
theorem openRightPointwiseEigenlineKernel_threshold_localized (m n : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    ENNReal.ofReal (1 - ε) ≤ openRightPointwiseEigenlineKernel m n z
      (openThresholdLocalizedLineMarks (m + 1) (n + 1) 51200000009 ε) := by
  let S := openThresholdLocalizedLineMarks (m + 1) (n + 1) 51200000009 ε
  let G := openProfileLocalized n (thresholdLocalizationRadius (m + 1) ε) ε
  have hS : MeasurableSet S := measurableSet_openThresholdLocalizedLineMarks _ _ _ _
  have hG : MeasurableSet G := measurableSet_openProfileLocalized _ _ _
  let f : (Fin n → ℝ) → ℝ≥0∞ := G.indicator (fun _ ↦ 1)
  let g : BandMatrix (m + 1) (n + 1) → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hG
  have hg : Measurable g := measurable_const.indicator hS
  have hP : densityPartition volume (openPinnedLineSliceDensity m n) z ≠ 0 := by
    rw [openPinnedLineSlicePartition_eq]
    exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero m n) (openPinnedProfilePartition_pos_ne_top m n z).1.ne'
  have hle : (∫⁻ p, f (separatedLogMassProfile p) ∂openPinnedLineChartLaw m n z) ≤
      ∫⁻ p, g (freeBlockChartLine p) ∂openPinnedLineChartLaw m n z := by
    change (∫⁻ p, f (separatedLogMassProfile p) ∂normalizedDensityMeasure volume (openPinnedLineSliceDensity m n) 0 z) ≤
      ∫⁻ p, g (freeBlockChartLine p) ∂normalizedDensityMeasure volume (openPinnedLineSliceDensity m n) 0 z
    have hf' : Measurable (fun p : FreeBlockChart m n ↦ f (separatedLogMassProfile p)) :=
      hf.comp (measurable_separatedLogMassProfile m n)
    have hg' : Measurable (fun p : FreeBlockChart m n ↦ g (freeBlockChartLine p)) :=
      hg.comp measurable_freeBlockChartLine
    rw [lintegral_normalizedDensityMeasure _ (measurable_openPinnedLineSliceDensity m n) hP hf',
      lintegral_normalizedDensityMeasure _ (measurable_openPinnedLineSliceDensity m n) hP hg']
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply lintegral_mono_ae
    filter_upwards [ae_blockMass_freeBlockChartVector_pos m n] with p hp
    apply mul_le_mul_of_nonneg_left _ zero_le
    by_cases hgood : separatedLogMassProfile p ∈ G
    · have hs : freeBlockChartLine p ∈ S := freeBlockChartLine_mem_openLocalized p hp hε hε₁ hgood
      simp only [f, g, Set.indicator_of_mem hgood, Set.indicator_of_mem hs, le_refl]
    · simp only [f, Set.indicator_of_notMem hgood, zero_le]
  rw [lintegral_openPinnedLineChartLaw_profile m n z hf] at hle
  change ENNReal.ofReal (1 - ε) ≤ openRightPointwiseEigenlineKernel m n z S
  calc
    _ ≤ openPinnedLogProfileLaw m n z G := openPinnedLogProfileLaw_threshold_localized m n z hz hε hε₁
    _ = ∫⁻ y, f y ∂openPinnedLogProfileLaw m n z := by simp only [f, lintegral_indicator_const hG, one_mul]
    _ ≤ ∫⁻ p, g (freeBlockChartLine p) ∂openPinnedLineChartLaw m n z := hle
    _ = openRightPointwiseEigenlineKernel m n z S := by
      rw [openRightPointwiseEigenlineKernel, ← Kernel.lintegral_map _ measurable_freeBlockChartLine _ hg]
      simp only [g, lintegral_indicator_const hS, one_mul]


theorem openLeftPointwiseEigenlineKernel_threshold_localized (m n : ℕ) (z : ℂ)
    (hz : ‖z‖≤1) {ε : ℝ} (hε : 0<ε) (hε₁ : ε<1/2) :
    ENNReal.ofReal (1-ε) ≤ openLeftPointwiseEigenlineKernel m n z
      (openThresholdLocalizedLineMarks (m+1) (n+1) 51200000009 ε) := by
  rw [openLeftPointwiseEigenlineKernel,Kernel.comap_apply]
  exact openRightPointwiseEigenlineKernel_threshold_localized m n (Complex.conjCLE z)
    (by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hz) hε hε₁

end NHBandPoisson
