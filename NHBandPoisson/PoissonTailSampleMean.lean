module

public import NHBandPoisson.PoissonTailEnvelope
public import NHBandPoisson.PoissonTailRatioMean

/-! Transfer the two estimates of (4.4) to the spectral sample.
The Gaussian weight is bounded by one. Transposition preserves both
the sample law and the disk event. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeTranspose_disk (z : ℂ) (r : ℝ)
    {F : OpenSpectralSample W n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in openSpectralDiskEvent z r,F (probeTranspose p) ∂openSpectralCountingLaw W n) =
      ∫⁻ p in openSpectralDiskEvent z r,F p ∂openSpectralCountingLaw W n := by
  let G (A : BandMatrix W n) := ∑ j,(openSpectralDiskEvent z r).indicator F (A,j)
  have hG : Measurable G := Finset.measurable_fun_sum _ fun _ _ ↦
    (hF.indicator (measurableSet_poissonSampleDisk z r)).comp (measurable_id.prodMk measurable_const)
  have ht : Measurable (Matrix.transpose : BandMatrix W n → BandMatrix W n) :=
    continuous_id.matrix_transpose.measurable
  have he : (∫⁻ A,G Aᵀ ∂openMatrixLaw W n) = ∫⁻ A,G A ∂openMatrixLaw W n := by
    rw [← lintegral_map hG ht,openMatrixLaw_map_transpose]
  have hm : Measurable (fun p ↦ F (probeTranspose p)) := hF.comp measurable_probeTranspose
  rw [lintegral_poissonSampleDisk z r hm,lintegral_poissonSampleDisk z r hF]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro A
  apply Finset.sum_congr rfl
  intro j _
  have h := orderedEigenvalues_eq_of_charpoly_eq (Matrix.charpoly_transpose A)
  by_cases hj : orderedEigenvalues A j ∈ ball z r
  · rw [indicator_of_mem (show (A,j) ∈ openSpectralDiskEvent z r from hj),
      indicator_of_mem (show (Aᵀ,j) ∈ openSpectralDiskEvent z r from by
        change orderedEigenvalues Aᵀ j ∈ ball z r; rw [h]; exact hj)]
    rfl
  · rw [indicator_of_notMem (show (A,j) ∉ openSpectralDiskEvent z r from hj),
      indicator_of_notMem (show (Aᵀ,j) ∉ openSpectralDiskEvent z r from by
        change orderedEigenvalues Aᵀ j ∉ ball z r; rw [h]; exact hj)]

theorem probeTailTest_density_le (i : Site W n) (z : ℂ) :
    boxRowMarkedDensity (probeOpenSupport W n) i (fun q ↦ ENNReal.ofReal (probeTailTest i q)) z ≤
      ∫⁻ A,ENNReal.ofReal (probeTailCost i.1 (pinnedRowCandidate A z i)) ∂openMatrixLaw W n := by
  let F (v : BandVector W n) := ENNReal.ofReal (probeTailCost i.1 v)
  have hF : Measurable F := (measurable_probeTailCost i.1).ennreal_ofReal
  change _ ≤ ∫⁻ A,F (pinnedRowCandidate A z i) ∂openMatrixLaw W n
  rw [lintegral_openPinnedRowCandidate_eq_exterior z i F hF]
  apply lintegral_mono
  intro x
  unfold gaussianRowMarkedIntensity probeTailTest
  simp only [pinnedRowCandidate_addGaussianRow,lintegral_const,measure_univ,mul_one]
  apply mul_le_of_le_one_left zero_le
  apply ENNReal.ofReal_le_one.mpr
  refine (div_le_self (Real.exp_pos _).le (by linarith [Real.pi_gt_three])).trans ?_
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by unfold gaussianRowSpectralVariance; positivity))

def probeSampleRowCost (i : Site W n) (p : OpenSpectralSample W n) :=
  ENNReal.ofReal (poissonSampleMark p i) *
    ENNReal.ofReal (probeTailTest i (orderedEigenvalues p.1 p.2,p.1))

theorem measurable_probeSampleRowCost (i : Site W n) : Measurable (probeSampleRowCost i) :=
  (measurable_poissonSampleMark i).ennreal_ofReal.mul (measurable_probeSampleTest i).ennreal_ofReal

theorem probeSampleRowCost_disk (hW : 0<W) (i : Site W n)
    {z : ℂ} {r C : ℝ} (h : ∀ w ∈ ball z r,
      (∫⁻ A,ENNReal.ofReal (probeTailCost i.1 (pinnedRowCandidate A w i))
        ∂openMatrixLaw W n) ≤ ENNReal.ofReal C) :
    (∫⁻ p in openSpectralDiskEvent z r,probeSampleRowCost i p ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal C * volume (ball z r) := by
  let H (q : ℂ × BandMatrix W n) := ENNReal.ofReal (probeTailTest i q)
  let K := (Prod.fst ⁻¹' ball z r).indicator H
  have hK : Measurable K := (measurable_probeTailTest i).ennreal_ofReal.indicator
    (measurable_fst measurableSet_ball)
  rw [lintegral_poissonSampleDisk z r (measurable_probeSampleRowCost i)]
  refine le_trans (b:=∫⁻ A,boxRowMarkedSpectralSum (probeOpenSupport W n) i K A
    ∂openMatrixLaw W n) ?_ ?_
  · apply le_of_eq
    apply lintegral_congr
    intro A
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    by_cases hj : orderedEigenvalues A j ∈ ball z r
    · rw [indicator_of_mem (show (A,j) ∈ openSpectralDiskEvent z r from hj)]
      unfold probeSampleRowCost K
      rw [poissonSampleMark_ofReal,indicator_of_mem
        (show (orderedEigenvalues A j,A) ∈ Prod.fst ⁻¹' ball z r from hj)]
    · rw [indicator_of_notMem (show (A,j) ∉ openSpectralDiskEvent z r from hj)]
      unfold K
      rw [indicator_of_notMem (show (orderedEigenvalues A j,A) ∉ Prod.fst ⁻¹' ball z r from hj),mul_zero]
  · unfold probeOpenSupport
    rw [lintegral_openRowMarkedSpectralSum hW i hK]
    unfold K
    rw [boxRowMarkedDensity_first_indicator,lintegral_indicator measurableSet_ball,← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact (probeTailTest_density_le i w).trans (h w hw)

theorem probeSampleCost_disk (hW : 0<W) {z : ℂ} {r C : ℝ} (hC : 0≤C)
    (h : ∀ i : Site W n,∀ w ∈ ball z r,
      (∫⁻ A,ENNReal.ofReal (probeTailCost i.1 (pinnedRowCandidate A w i))
        ∂openMatrixLaw W n) ≤ ENNReal.ofReal C) :
    (∫⁻ p in openSpectralDiskEvent z r,ENNReal.ofReal (probeSampleCost p) ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal (C*((W*n:ℕ):ℝ)) * volume (ball z r) := by
  have he (p : OpenSpectralSample W n) :
      ENNReal.ofReal (probeSampleCost p) = ∑ i,probeSampleRowCost i p := by
    have hp (i : Site W n) : 0 ≤ poissonSampleMark p i *
        probeTailCost i.1 (pinnedRowCandidate p.1 (orderedEigenvalues p.1 p.2) i) :=
      mul_nonneg (poissonOpenMark_nonneg _ _ i) (probeTailCost_nonneg _ _)
    rw [probeSampleCost,ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp i]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (poissonOpenMark_nonneg _ _ i)
  simp_rw [he]
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_probeSampleRowCost i]
  refine (Finset.sum_le_sum fun i _ ↦ probeSampleRowCost_disk hW i (h i)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_site,ENNReal.ofReal_mul hC,
    ENNReal.ofReal_natCast]
  ac_rfl

end NHBandPoisson

