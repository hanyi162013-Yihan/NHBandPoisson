module

public import NHBandPoisson.PinnedLineKernel
public import NHBandPoisson.ProfileLocalization
public import NHBandPoisson.CyclicSiteIntervals

/-! Localization of the actual unit eigenline on a consecutive site interval. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ m n : ℕ}

/-- The unit line has at least `1-ε` of its squared norm in a cyclic interval
of at most `C W (W+1) ε⁻⁴` sites. -/
def localizedLineMarks (W ℓ : ℕ) [NeZero (ℓ * W)] (C ε : ℝ) : Set (BandMatrix W ℓ) :=
  {P | ∃ (a : ℤ) (L : ℕ),
    ((cyclicSiteInterval W ℓ a L).card : ℝ) ≤ C * (W : ℝ) * ((W : ℝ) + 1) / ε ^ 4 ∧
    1 - ε ≤ markedSiteMass P (cyclicSiteInterval W ℓ a L)}

theorem measurableSet_localizedLineMarks (W ℓ : ℕ) [NeZero (ℓ * W)] (C ε : ℝ) :
    MeasurableSet (localizedLineMarks W ℓ C ε) := by
  have h : localizedLineMarks W ℓ C ε = ⋃ a : ℤ, ⋃ L : ℕ,
      {P : BandMatrix W ℓ | ((cyclicSiteInterval W ℓ a L).card : ℝ) ≤
        C * (W : ℝ) * ((W : ℝ) + 1) / ε ^ 4} ∩
      {P | 1 - ε ≤ markedSiteMass P (cyclicSiteInterval W ℓ a L)} := by
    ext P
    simp [localizedLineMarks]
  rw [h]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro L
  exact (measurableSet_le measurable_const measurable_const).inter
    (measurableSet_le measurable_const (continuous_markedSiteMass _).measurable)

theorem normalizedProfileBlockMass_eq_freeBlockChartLine (p : FreeBlockChart m n)
    (hp : ∀ b, 0 < blockMass (freeBlockChartVector p) b) (b : Fin (n + 1)) :
    normalizedProfileBlockMass (separatedLogMassProfile p) b = markedBlockMass (freeBlockChartLine p) b := by
  let v := freeBlockChartVector p
  have hmass (i : Fin (n + 1)) :
      pinnedProfileMass (separatedLogMassProfile p) i = blockMass v i / blockMass v 0 := by
    rw [separatedLogMassProfile_freeBlockChartVector]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change 1 = blockMass v 0 / blockMass v 0
      exact (div_self (hp 0).ne').symm
    · simp only [pinnedProfileMass, Fin.cons_succ, logMassProfile, Real.exp_sub, Real.exp_log (hp _), v]
  rw [normalizedProfileBlockMass, freeBlockChartLine, markedBlockMass_lineProjector,
    blockMass_unitLineRepresentative (freeBlockChartVector_ne_zero p)]
  simp_rw [hmass, ← Finset.sum_div]
  change (blockMass v b / blockMass v 0) / (totalMass v / blockMass v 0) = blockMass v b / totalMass v
  exact div_div_div_cancel_right₀ (hp 0).ne' _ _

private theorem freeBlockChartLine_mem_localized (p : FreeBlockChart m n)
    (hp : ∀ b, 0 < blockMass (freeBlockChartVector p) b) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2)
    (hgood : separatedLogMassProfile p ∈ profileLocalized n (profileLocalizationRadius (m + 1) ε) ε) :
    freeBlockChartLine p ∈ localizedLineMarks (m + 1) (n + 1) 800000009 ε := by
  obtain ⟨c, hc⟩ := hgood
  let r := 4 * profileLocalizationRadius (m + 1) ε
  let a : ℤ := ((c.val : ℤ) - r) * ((m + 1 : ℕ) : ℤ)
  let L := (2 * r + 1) * (m + 1)
  have hlength : (L : ℝ) ≤ 800000009 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / ε ^ 4 := by
    have h : ((2 * r + 1 : ℕ) : ℝ) ≤ 800000009 * (((m + 1 : ℕ) : ℝ) + 1) / ε ^ 4 := by
      dsimp [r]
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one, ← mul_assoc, show (2 : ℝ) * 4 = 8 by norm_num] using
        localizationBlockLength_le (m + 1) hε hε₁
    rw [show (L : ℝ) = ((2 * r + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) from Nat.cast_mul _ _]
    calc
      _ ≤ (800000009 * (((m + 1 : ℕ) : ℝ) + 1) / ε ^ 4) * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hcard : ((cyclicSiteInterval (m + 1) (n + 1) a L).card : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast card_cyclicSiteInterval_le (m + 1) (n + 1) a L
  refine ⟨a, L, hcard.trans hlength, ?_⟩
  have hshare : normalizedProfileShare (separatedLogMassProfile p) (cyclicBlockBall c r) =
      markedSiteMass (freeBlockChartLine p) (cyclicBlockBall c r ×ˢ Finset.univ) := by
    rw [normalizedProfileShare_eq_sum, markedSiteMass_wholeBlocks]
    exact Finset.sum_congr rfl fun b _ ↦ normalizedProfileBlockMass_eq_freeBlockChartLine p hp b
  change 1 - ε ≤ normalizedProfileShare (separatedLogMassProfile p) (cyclicBlockBall c r) at hc
  rw [hshare] at hc
  refine hc.trans ?_
  simp only [freeBlockChartLine, markedSiteMass_lineProjector]
  exact Finset.sum_le_sum_of_subset_of_nonneg (cyclicBlockBall_sites_subset (m + 1) (n + 1) c r)
    (fun i _ _ ↦ sq_nonneg _)

/-- Localization in the full Kac--Rice right-eigenline kernel at each bulk point. -/
theorem rightPointwiseEigenlineKernel_localized (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ)
    (hz : ‖z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2) :
    ENNReal.ofReal (1 - ε) ≤ rightPointwiseEigenlineKernel m n z
      (localizedLineMarks (m + 1) (n + 1) 800000009 ε) := by
  let S := localizedLineMarks (m + 1) (n + 1) 800000009 ε
  let G := profileLocalized n (profileLocalizationRadius (m + 1) ε) ε
  have hS : MeasurableSet S := measurableSet_localizedLineMarks _ _ _ _
  have hG : MeasurableSet G := measurableSet_profileLocalized _ _ _
  let f : (Fin n → ℝ) → ℝ≥0∞ := G.indicator (fun _ ↦ 1)
  let g : BandMatrix (m + 1) (n + 1) → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hG
  have hg : Measurable g := measurable_const.indicator hS
  have hP : densityPartition volume (pinnedLineSliceDensity m n) z ≠ 0 := by
    rw [pinnedLineSlicePartition_eq]
    exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero m n) (pinnedProfilePartition_pos m n (by omega) z hz).ne'
  have hle : (∫⁻ p, f (separatedLogMassProfile p) ∂pinnedLineChartLaw m n z) ≤
      ∫⁻ p, g (freeBlockChartLine p) ∂pinnedLineChartLaw m n z := by
    change (∫⁻ p, f (separatedLogMassProfile p) ∂normalizedDensityMeasure volume (pinnedLineSliceDensity m n) 0 z) ≤
      ∫⁻ p, g (freeBlockChartLine p) ∂normalizedDensityMeasure volume (pinnedLineSliceDensity m n) 0 z
    have hf' : Measurable (fun p : FreeBlockChart m n ↦ f (separatedLogMassProfile p)) :=
      hf.comp (measurable_separatedLogMassProfile m n)
    have hg' : Measurable (fun p : FreeBlockChart m n ↦ g (freeBlockChartLine p)) :=
      hg.comp measurable_freeBlockChartLine
    rw [lintegral_normalizedDensityMeasure _ (measurable_pinnedLineSliceDensity m n) hP hf',
      lintegral_normalizedDensityMeasure _ (measurable_pinnedLineSliceDensity m n) hP hg']
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply lintegral_mono_ae
    filter_upwards [ae_blockMass_freeBlockChartVector_pos m n] with p hp
    apply mul_le_mul_of_nonneg_left _ zero_le
    by_cases hgood : separatedLogMassProfile p ∈ G
    · have hs : freeBlockChartLine p ∈ S := freeBlockChartLine_mem_localized p hp hε hε₁ hgood
      simp only [f, g, Set.indicator_of_mem hgood, Set.indicator_of_mem hs, le_refl]
    · simp only [f, Set.indicator_of_notMem hgood, zero_le]
  rw [lintegral_pinnedLineChartLaw_profile m n (by omega) z hz hf] at hle
  change ENNReal.ofReal (1 - ε) ≤ rightPointwiseEigenlineKernel m n z S
  calc
    _ ≤ pinnedLogProfileLaw m n z G := pinnedLogProfileLaw_localized m n hn z hz hε
    _ = ∫⁻ y, f y ∂pinnedLogProfileLaw m n z := by simp only [f, lintegral_indicator_const hG, one_mul]
    _ ≤ ∫⁻ p, g (freeBlockChartLine p) ∂pinnedLineChartLaw m n z := hle
    _ = rightPointwiseEigenlineKernel m n z S := by
      rw [rightPointwiseEigenlineKernel, ← Kernel.lintegral_map _ measurable_freeBlockChartLine _ hg]
      simp only [g, lintegral_indicator_const hS, one_mul]

end NHBandPoisson
