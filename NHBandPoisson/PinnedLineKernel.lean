module

public import NHBandPoisson.PinnedLineChart
public import NHBandPoisson.PointwiseProfileLaw
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! The full pointwise eigenline law obtained by normalizing each Kac--Rice slice. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

noncomputable def pinnedLineSliceDensity (m n : ℕ) (p : ℂ × FreeBlockChart m n) : ℝ≥0∞ :=
  separatedProfileRadialWeight p.2 * logProfileWeightWidth m n (p.1, separatedLogMassProfile p.2)

theorem measurable_pinnedLineSliceDensity (m n : ℕ) : Measurable (pinnedLineSliceDensity m n) :=
  ((measurable_separatedProfileRadialWeight m n).comp measurable_snd).mul
    ((measurable_logProfileWeightWidth m n).comp (measurable_fst.prodMk
      ((measurable_separatedLogMassProfile m n).comp measurable_snd)))

theorem lintegral_pinnedLineSliceDensity_profile (m n : ℕ) (z : ℂ)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, pinnedLineSliceDensity m n (z,p) * F (separatedLogMassProfile p)) =
      pinnedChartMassConstantWidth m n * ∫⁻ y, logProfileWeightWidth m n (z,y) * F y := by
  have h : Measurable (fun y : Fin n → ℝ ↦ logProfileWeightWidth m n (z,y) * F y) :=
    ((measurable_logProfileWeightWidth m n).comp (measurable_const.prodMk measurable_id)).mul hF
  simpa only [pinnedLineSliceDensity, mul_assoc] using lintegral_separatedProfile_radial_volume m n h

theorem pinnedLineSlicePartition_eq (m n : ℕ) (z : ℂ) :
    densityPartition volume (pinnedLineSliceDensity m n) z =
      pinnedChartMassConstantWidth m n * pinnedProfilePartition m n z := by
  simpa only [mul_one, pinnedProfilePartition, densityPartition] using
    (lintegral_pinnedLineSliceDensity_profile m n z (measurable_const (a := (1 : ℝ≥0∞))))

noncomputable def pinnedLineChartLaw (m n : ℕ) : Kernel ℂ (FreeBlockChart m n) :=
  ⟨normalizedDensityMeasure volume (pinnedLineSliceDensity m n) 0,
    measurable_normalizedDensityMeasure (measurable_pinnedLineSliceDensity m n) 0⟩

private theorem isMarkovKernel_pinnedLineChartLaw (m n : ℕ) (hn : 4 ≤ n + 1) :
    IsMarkovKernel (pinnedLineChartLaw m n) := by
  constructor
  intro z
  exact isProbabilityMeasure_normalizedDensityMeasure _ (by
    rw [pinnedLineSlicePartition_eq]
    exact ENNReal.mul_ne_top (pinnedChartMassConstantWidth_ne_top m n) (pinnedProfilePartition_ne_top m n hn z))

/-- Right eigenline law at a prescribed spectral parameter. -/
noncomputable def rightPointwiseEigenlineKernel (m n : ℕ) : Kernel ℂ (BandMatrix (m + 1) (n + 1)) :=
  (pinnedLineChartLaw m n).map freeBlockChartLine

theorem isMarkovKernel_rightPointwiseEigenlineKernel (m n : ℕ) (hn : 4 ≤ n + 1) :
    IsMarkovKernel (rightPointwiseEigenlineKernel m n) := by
  let : IsMarkovKernel (pinnedLineChartLaw m n) := isMarkovKernel_pinnedLineChartLaw m n hn
  unfold rightPointwiseEigenlineKernel
  exact Kernel.IsMarkovKernel.map (pinnedLineChartLaw m n) measurable_freeBlockChartLine

private theorem lintegral_countingMeasure_pinnedLineSliceDensity (m n : ℕ) (hn : 4 ≤ n + 1)
    {F : EigenpairMark (m + 1) (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rightEigenpairCountingMeasure (m + 1) (n + 1)) =
      ∫⁻ z : ℂ, ∫⁻ q, pinnedLineSliceDensity m n (z,q) * F (z, freeBlockChartLine q) := by
  let E := spectralFreeBlockChart m n
  let G (p : ℂ × FreeBlockChart m n) := F (p.1, freeBlockChartLine p.2)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (measurable_freeBlockChartLine.comp measurable_snd))
  have he : ∀ᵐ p ∂rightEigenpairCountingMeasure (m + 1) (n + 1),
      F p = G (E (pinnedCoordinates (0,0) p)) := by
    filter_upwards [ae_counting_freeBlockChartLine (m := m) hn] with p hp
    simp only [G, E, spectralFreeBlockChart_fst, pinnedCoordinates_at_pin, hp, Prod.eta]
  have hGC : Measurable (fun x ↦ G (E x)) := hG.comp E.measurable
  rw [lintegral_congr_ae he,
    lintegral_countingMeasure_pinnedCoordinates_logProfileWeight m n hn hGC]
  let H (p : ℂ × FreeBlockChart m n) := pinnedLineSliceDensity m n p * G p
  have hH : Measurable H := (measurable_pinnedLineSliceDensity m n).mul hG
  have hEq (x : BandVector (m + 1) (n + 1)) :
      H (E x) = (∏ b, (ENNReal.ofReal (blockMass (pinnedVector (0,0) x) b ^ (m + 1)))⁻¹) *
        (logProfileWeightWidth m n (x (0,0), logMassProfile (pinnedVector (0,0) x)) * G (E x)) := by
    dsimp only [H, pinnedLineSliceDensity]
    have hR : separatedProfileRadialWeight (E x).2 = _ := separatedProfileRadialWeight_eq m n x
    have hL : separatedLogMassProfile (E x).2 = _ := separatedLogMassProfile_eq m n x
    rw [hR, hL, show (E x).1 = x (0,0) from spectralFreeBlockChart_fst m n x, mul_assoc]
  rw [← lintegral_congr hEq, (measurePreserving_spectralFreeBlockChart m n).lintegral_comp hH]
  change (∫⁻ p, H p ∂(volume : Measure ℂ).prod (volume : Measure (FreeBlockChart m n))) = _
  exact lintegral_prod _ hH.aemeasurable

/-- The right pointwise eigenline kernel disintegrates the actual joint intensity
against its explicit spectral marginal density. -/
theorem lintegral_countingMeasure_rightPointwiseEigenlineKernel (m n : ℕ) (hn : 4 ≤ n + 1)
    {F : EigenpairMark (m + 1) (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rightEigenpairCountingMeasure (m + 1) (n + 1)) =
      ∫⁻ z : ℂ, (pinnedChartMassConstantWidth m n * pinnedProfilePartition m n z) *
        ∫⁻ P, F (z,P) ∂rightPointwiseEigenlineKernel m n z := by
  rw [lintegral_countingMeasure_pinnedLineSliceDensity m n hn hF]
  apply lintegral_congr
  intro z
  have hFz : Measurable (fun P ↦ F (z,P)) := hF.comp (measurable_const.prodMk measurable_id)
  have hP : densityPartition volume (pinnedLineSliceDensity m n) z ≠ ∞ := by
    rw [pinnedLineSlicePartition_eq]
    exact ENNReal.mul_ne_top (pinnedChartMassConstantWidth_ne_top m n) (pinnedProfilePartition_ne_top m n hn z)
  rw [rightPointwiseEigenlineKernel, Kernel.lintegral_map _ measurable_freeBlockChartLine _ hFz,
    ← pinnedLineSlicePartition_eq]
  exact lintegral_density_eq_partition_mul _ (measurable_pinnedLineSliceDensity m n) hP
    (hFz.comp measurable_freeBlockChartLine)

theorem lintegral_pinnedLineChartLaw_profile (m n : ℕ) (hn : 3 ≤ n + 1) (z : ℂ) (hz : ‖z‖ ≤ 1)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F (separatedLogMassProfile q) ∂pinnedLineChartLaw m n z) =
      ∫⁻ y, F y ∂pinnedLogProfileLaw m n z := by
  have hZ := (pinnedProfilePartition_pos m n hn z hz).ne'
  have hC := pinnedChartMassConstantWidth_ne_zero m n
  have hP : densityPartition volume (pinnedLineSliceDensity m n) z ≠ 0 := by
    rw [pinnedLineSlicePartition_eq]
    exact mul_ne_zero hC hZ
  change (∫⁻ q, F (separatedLogMassProfile q) ∂normalizedDensityMeasure volume
    (pinnedLineSliceDensity m n) 0 z) = _
  have hFc : Measurable (fun q : FreeBlockChart m n ↦ F (separatedLogMassProfile q)) :=
    hF.comp (measurable_separatedLogMassProfile m n)
  rw [lintegral_normalizedDensityMeasure _ (measurable_pinnedLineSliceDensity m n) hP hFc,
    lintegral_pinnedLineSliceDensity_profile m n z hF, pinnedLineSlicePartition_eq,
    pinnedLogProfileLaw, lintegral_normalizedDensityMeasure _ (measurable_logProfileWeightWidth m n) hZ hF,
    ENNReal.mul_inv, mul_assoc, mul_left_comm (pinnedProfilePartition m n z)⁻¹,
    ← mul_assoc, ENNReal.inv_mul_cancel hC (pinnedChartMassConstantWidth_ne_top m n), one_mul]
  · rfl
  · exact Or.inl hC
  · exact Or.inr hZ

end NHBandPoisson
