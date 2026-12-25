module

public import NHBandPoisson.CriticalRingBlockEquidistribution
public import NHBandPoisson.UniformShrinkingEnergyEigenlineBridge
public import NHBandPoisson.LocalizationCounts
public import NHBandPoisson.ProfileAnnulusCounting
public import NHBandPoisson.WindowEigenlineFailureProbability

/-! The critical equidistribution bound holds uniformly in shrinking
spectral disks and controls the expected count of flat marked eigenpairs. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

/-- Unit-projector marks whose scaled block masses all lie within `ε` of one. -/
def blockEquidistributedLineMarks (W ℓ : ℕ) (ε : ℝ) : Set (BandMatrix W ℓ) :=
  {P | ∀ j, |(ℓ : ℝ) * markedBlockMass P j - 1| ≤ ε}

theorem measurableSet_blockEquidistributedLineMarks (W ℓ : ℕ) (ε : ℝ) :
    MeasurableSet (blockEquidistributedLineMarks W ℓ ε) := by
  rw [blockEquidistributedLineMarks, ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le
    (((continuous_markedBlockMass j).const_mul (ℓ : ℝ)).sub continuous_const).abs.measurable measurable_const

theorem ae_normalizedProfileBlockMass_markedLogMassProfile_eq (m k : ℕ)
    (hk : 4 ≤ k + 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∀ᵐ P ∂rightPointwiseEigenlineKernel m k z,
      ∀ j, normalizedProfileBlockMass (markedLogMassProfile P) j = markedBlockMass P j := by
  have hSet : MeasurableSet {P : BandMatrix (m + 1) (k + 1) |
      ∀ j, normalizedProfileBlockMass (markedLogMassProfile P) j = markedBlockMass P j} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
      ((continuous_normalizedProfileBlockMass j).measurable.comp measurable_markedLogMassProfile)
      (continuous_markedBlockMass j).measurable
  rw [rightPointwiseEigenlineKernel, Kernel.map_apply _ measurable_freeBlockChartLine]
  apply (ae_map_iff measurable_freeBlockChartLine.aemeasurable hSet).mpr
  have hZ : densityPartition volume (pinnedLineSliceDensity m k) z ≠ 0 := by
    rw [pinnedLineSlicePartition_eq]
    exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero m k)
      (pinnedProfilePartition_pos m k (by omega) z hz).ne'
  have hAC : pinnedLineChartLaw m k z ≪ (volume : Measure (FreeBlockChart m k)) := by
    change normalizedDensityMeasure volume (pinnedLineSliceDensity m k) 0 z ≪ _
    rw [normalizedDensityMeasure, ite_eq_right hZ]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  filter_upwards [hAC.ae_le (ae_blockMass_freeBlockChartVector_pos m k)] with p hp j
  rw [markedLogMassProfile_freeBlockChartLine p hp]
  exact normalizedProfileBlockMass_eq_freeBlockChartLine p hp j

theorem rightEigenlineIncrementLaw_blockEquidistributed_eq (m k : ℕ) (hk : 4 ≤ k + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (ε : ℝ) :
    (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k + 1))).real
      {y | ∀ j, |((k + 1 : ℕ) : ℝ) *
        normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j - 1| ≤ ε} =
      (rightPointwiseEigenlineKernel (m + 1) k z).real
        (blockEquidistributedLineMarks (m + 2) (k + 1) ε) := by
  let A : Set (RingIncrements (k + 1)) := {y | ∀ j, |((k + 1 : ℕ) : ℝ) *
    normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j - 1| ≤ ε}
  have hA : MeasurableSet A := by
    dsimp only [A]
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      (((continuous_normalizedProfileBlockMass j).comp (pinnedIncrementEquiv k).symm.continuous
        |>.const_mul (((k + 1 : ℕ) : ℝ))).sub continuous_const).abs.measurable measurable_const
  have hF := (pinnedIncrementEquiv k).continuous.measurable.comp
    (measurable_markedLogMassProfile (W := m + 2) (k := k))
  change ((rightPointwiseEigenlineKernel (m + 1) k z).map
    (pinnedIncrementEquiv k ∘ markedLogMassProfile)).real A = _
  rw [map_measureReal_apply hF hA]
  apply measureReal_congr
  filter_upwards [ae_normalizedProfileBlockMass_markedLogMassProfile_eq (m + 1) k hk z hz] with P hP
  apply propext
  change (∀ j, |((k + 1 : ℕ) : ℝ) * normalizedProfileBlockMass
    ((pinnedIncrementEquiv k).symm ((pinnedIncrementEquiv k) (markedLogMassProfile P))) j - 1| ≤ ε) ↔
      (∀ j, |((k + 1 : ℕ) : ℝ) * markedBlockMass P j - 1| ≤ ε)
  simp only [ContinuousLinearEquiv.symm_apply_apply, hP]

theorem eventually_uniform_rightPointwiseEigenlineKernel_blockEquidistributed_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2 ≤ B)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSmall : Tendsto ε atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      rightPointwiseEigenlineKernel (m n + 1) (k n) z
        (blockEquidistributedLineMarks (m n + 2) (k n + 1) (ε n)) ≤ ENNReal.ofReal η := by
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let P (n : ℕ) (z : ℂ) := (rightPointwiseEigenlineKernel (m n + 1) (k n) z).real
    (blockEquidistributedLineMarks (m n + 2) (k n + 1) (ε n))
  have hS (n : ℕ) : (S n).Nonempty := ⟨0, by simpa only [S, mem_ofPred_eq, norm_zero] using hr n⟩
  have hP (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) : Tendsto (fun n ↦ P n (z n)) atTop (𝓝 0) := by
    have hz' (n : ℕ) : ‖z n‖ ≤ 1 := (hz n : ‖z n‖ ≤ r n).trans (hr' n)
    have hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B := by
      filter_upwards [hRadius] with n hn
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz n) 2) (by positivity)).trans hn
    refine (tendsto_rightEigenline_blockEquidistributionProbability_zero_of_positive_ratio
      m k z hk hK hz' hWidth hRatioPos hB hRatio hEnergy hε hSmall).congr fun n ↦ ?_
    exact rightEigenlineIncrementLaw_blockEquidistributed_eq (m n) (k n) (hk n) (z n) (hz' n) (ε n)
  filter_upwards [eventually_forall_mem_of_tendsto_along_selections S hS P 0 hP (Iio η) (Iio_mem_nhds hη)]
    with n hn z hz
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m n + 1) (k n)) :=
    isMarkovKernel_rightPointwiseEigenlineKernel (m n + 1) (k n) (hk n)
  let A := blockEquidistributedLineMarks (m n + 2) (k n + 1) (ε n)
  have h := hn z hz
  change (rightPointwiseEigenlineKernel (m n + 1) (k n) z).real A < η at h
  change rightPointwiseEigenlineKernel (m n + 1) (k n) z A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (rightPointwiseEigenlineKernel (m n + 1) (k n) z) A)]
  exact ENNReal.ofReal_le_ofReal h.le

theorem eventually_countingMeasure_blockEquidistributed_le_of_positive_ratio
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2 ≤ B)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSmall : Tendsto ε atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ U : Set ℂ, MeasurableSet U → (∀ z ∈ U, ‖z‖ ≤ r n) →
      let A := blockEquidistributedLineMarks (m n + 2) (k n + 1) (ε n)
      let μ := rightEigenpairCountingMeasure (m n + 2) (k n + 1)
      let ν := leftEigenpairCountingMeasure (m n + 2) (k n + 1)
      μ (U ×ˢ A) ≤ ENNReal.ofReal η * μ (U ×ˢ univ) ∧
        ν (U ×ˢ A) ≤ ENNReal.ofReal η * ν (U ×ˢ univ) := by
  filter_upwards [eventually_uniform_rightPointwiseEigenlineKernel_blockEquidistributed_le
    m k hk hK hWidth hRatioPos hB hRatio r hr hr' hRadius hε hSmall hη] with n hn U hU hSub
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m n + 1) (k n)) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ (hk n)
  let : IsMarkovKernel (leftPointwiseEigenlineKernel (m n + 1) (k n)) :=
    isMarkovKernel_leftPointwiseEigenlineKernel _ _ (hk n)
  have hA := measurableSet_blockEquidistributedLineMarks (m n + 2) (k n + 1) (ε n)
  have hD := (measurable_const (a := pinnedChartMassConstantWidth (m n + 1) (k n))).mul
    (measurable_pinnedProfilePartition (m n + 1) (k n))
  exact ⟨count_measure_prod_le_of_kernel_le (g := id) measurable_id hD
      (lintegral_countingMeasure_rightPointwiseEigenlineKernel _ _ (hk n)) hU hA
      (fun z hz ↦ hn z (hSub z hz)),
    count_measure_prod_le_of_kernel_le (g := Complex.conjCLE) Complex.conjCLE.continuous.measurable hD
      (lintegral_countingMeasure_leftPointwiseEigenlineKernel _ _ (hk n)) hU hA
      (fun z hz ↦ by
        rw [leftPointwiseEigenlineKernel, Kernel.comap_apply]
        exact hn _ (by simpa only [Complex.conjCLE_apply, Complex.norm_conj] using hSub z hz))⟩

/-- In windows of bounded expected count, the probability of seeing
even one such eigenline, of either orientation, tends to zero. -/
theorem tendsto_matrixLaw_exists_blockEquidistributed_in_window_zero
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * (r n) ^ 2 ≤ B)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSmall : Tendsto ε atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n) {C : ℝ} (hC : 0 ≤ C)
    (hCount : ∀ᶠ n in atTop,
      (∫ A : BandMatrix (m n + 2) (k n + 1), (scaledBandWindowCount 1 0 (U n) A : ℝ)
        ∂matrixLaw (m n + 2) (k n + 1)) ≤ C) :
    Tendsto (fun n ↦ (matrixLaw (m n + 2) (k n + 1)).real
      (eigenlineWindowFailures (U n) (blockEquidistributedLineMarks (m n + 2) (k n + 1) (ε n))ᶜ))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun δ hδ ↦ Eventually.of_forall fun _ ↦ hδ.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  let η := δ / (4 * (C + 1))
  have hη : 0 < η := div_pos hδ (by positivity)
  filter_upwards [eventually_countingMeasure_blockEquidistributed_le_of_positive_ratio
    m k hk hK hWidth hRatioPos hB hRatio r hr hr' hRadius hε hSmall hη, hCount] with n hn hCn
  let A := blockEquidistributedLineMarks (m n + 2) (k n + 1) (ε n)
  let μ := matrixLaw (m n + 2) (k n + 1)
  have hA : MeasurableSet A := measurableSet_blockEquidistributedLineMarks _ _ _
  have hPair := hn (U n) (hU n) (hSub n)
  have hWindow : (fun w : ℂ ↦ (↑(1 : ℝ) : ℂ) * (w - 0)) ⁻¹' U n = U n := by
    ext w
    simp
  have hUpper := measureReal_eigenlineWindowFailures_le μ 1 0 (hU n) hA.compl hη.le
    (by simpa only [hWindow, compl_compl, indexedEigenpairCountingMeasure, μ,
      rightEigenpairCountingMeasure, A] using hPair.1)
    (by simpa only [hWindow, compl_compl, indexedEigenpairCountingMeasure, μ,
      leftEigenpairCountingMeasure, A] using hPair.2)
  rw [hWindow] at hUpper
  refine (hUpper.trans (mul_le_mul_of_nonneg_left hCn (by positivity))).trans_lt ?_
  have he : 2 * η * (C + 1) = δ / 2 := by
    dsimp [η]
    field_simp
    norm_num
  calc
    2 * η * C ≤ 2 * η * (C + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = δ / 2 := he
    _ < δ := by linarith

end NHBandPoisson
