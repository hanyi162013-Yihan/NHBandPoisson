module

public import NHBandPoisson.PoissonDirectionOpenEigenComparison
public import NHBandPoisson.LemmaTwoThree

/-! Exact transfer from the ordinary open right-profile intensity to
the pointwise right-eigenline counting kernel. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k n W : ℕ} {z : ℂ}

/-- The physical eigenline profile has the normalized Kac–Rice law
for every spectral parameter on the open path. -/
theorem map_openRightPointwiseEigenlineKernel_markedLogMassProfile (k n : ℕ) (z : ℂ) :
    (openRightPointwiseEigenlineKernel k n z).map markedLogMassProfile =
      openPinnedLogProfileLaw k n z := by
  have hP : densityPartition volume (openPinnedLineSliceDensity k n) z≠0 := by
    rw [openPinnedLineSlicePartition_eq]
    exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero k n)
      (openPinnedProfilePartition_pos_ne_top k n z).1.ne'
  have hac : openPinnedLineChartLaw k n z ≪ (volume : Measure (FreeBlockChart k n)) := by
    change normalizedDensityMeasure volume (openPinnedLineSliceDensity k n) 0 z ≪ _
    rw [normalizedDensityMeasure,ite_eq_right hP]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  ext S hS
  let F := S.indicator (1 : (Fin n → ℝ) → ℝ≥0∞)
  have hF : Measurable F := measurable_one.indicator hS
  have hf : Measurable (fun P : BandMatrix (k+1) (n+1) ↦ F (markedLogMassProfile P)) :=
    hF.comp measurable_markedLogMassProfile
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS,
    lintegral_map hF measurable_markedLogMassProfile,openRightPointwiseEigenlineKernel,
    Kernel.lintegral_map _ measurable_freeBlockChartLine _ hf,
    ← lintegral_openPinnedLineChartLaw_profile k n z hF]
  apply lintegral_congr_ae
  filter_upwards [hac.ae_le (ae_blockMass_freeBlockChartVector_pos k n)] with p hp
  rw [markedLogMassProfile_freeBlockChartLine p hp]

theorem open_marked_increments_eq (P : BandMatrix W (n+1)) :
    pathLogMassIncrements (markedBlockMass P) =
      pathLogMassIncrements (pinnedProfileMass (markedLogMassProfile P)) := by
  have h (b : Fin (n+1)) : Real.log (markedBlockMass P b)=
      Real.log (pinnedProfileMass (markedLogMassProfile P) b)+Real.log (markedBlockMass P 0) := by
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · simp [pinnedProfileMass]
    · simp only [pinnedProfileMass,Fin.cons_succ,markedLogMassProfile,Real.log_exp]
      ring
  funext e
  unfold pathLogMassIncrements
  rw [h e.succ,h e.castSucc]
  ring

/-- The normalization factor for an arbitrary measurable increment event
is exactly the partition, independent of the event. -/
theorem openRightIncrement_event_mass (k : ℕ) (z : ℂ)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (∫⁻ y in S,openRightUnmarkedIncrementWeight k n z y) =
      openPinnedProfilePartition k n z *
        openRightPointwiseEigenlineKernel k n z {P | pathLogMassIncrements (markedBlockMass P)∈S} := by
  let T (x : Fin n → ℝ) := pathLogMassIncrements (pinnedProfileMass x)
  have hT : Measurable T := measurable_pathLogMassIncrements.comp continuous_pinnedProfileMass.measurable
  let F := (T ⁻¹' S).indicator (1 : (Fin n → ℝ) → ℝ≥0∞)
  have hF : Measurable F := measurable_one.indicator (hT hS)
  have he : {P : BandMatrix (k+1) (n+1) | pathLogMassIncrements (markedBlockMass P)∈S} =
      markedLogMassProfile ⁻¹' (T ⁻¹' S) := by
    ext P
    rw [mem_ofPred_eq,open_marked_increments_eq]
    rfl
  have hU : Measurable (openRightUnmarkedLogWeight k n z) := by
    change Measurable ((fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedLogWeight k n p.1 p.2) ∘
      (fun y ↦ (z,y)))
    exact (measurable_openRightUnmarkedLogWeight k n).comp (measurable_const.prodMk measurable_id)
  have hmul : Measurable (fun u ↦ openRightUnmarkedLogWeight k n z u*F u) := hU.mul hF
  rw [he,← Measure.map_apply measurable_markedLogMassProfile (hT hS),
    map_openRightPointwiseEigenlineKernel_markedLogMassProfile,
    ← lintegral_indicator_one (hT hS),← lintegral_openLogProfileWeight_eq_partition_mul k n z hF,
    ← (measurePreserving_openPathCumulativeLog n).lintegral_comp hmul,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro y
  have hy : T (openPathCumulativeLog y)=y := pathLogMassIncrements_pinnedProfileMass y
  unfold F
  by_cases hs : y∈S
  · have hp : openPathCumulativeLog y∈T ⁻¹' S := by rwa [mem_preimage,hy]
    rw [indicator_of_mem hs,indicator_of_mem hp,Pi.one_apply,mul_one]
    rfl
  · have hn : openPathCumulativeLog y∉T ⁻¹' S := by rwa [mem_preimage,hy]
    rw [indicator_of_notMem hs,indicator_of_notMem hn,mul_zero]

/-- A simultaneous tail bound on the actual open right eigenline. -/
theorem openRightPointwiseEigenline_score_tail (k n : ℕ) (hz : ‖z‖≤1) {u : ℝ} (hu : 0≤u) :
    openRightPointwiseEigenlineKernel k n z {P | ∃ e,
      18/(k+1:ℕ)+Real.sqrt (44*u/(k+1:ℕ)) <
      |openPathEdgeScore (fun _ ↦ ‖z‖^2) (pathLogMassIncrements (markedBlockMass P)) e|} ≤
      (n+1:ℕ)*ENNReal.ofReal (8*(k+1:ℕ))*(n*ENNReal.ofReal (2*Real.exp (-u))) := by
  let S := {y : Fin n → ℝ | ∃ e, 18/(k+1:ℕ)+Real.sqrt (44*u/(k+1:ℕ)) <
    |openPathEdgeScore (fun _ ↦ ‖z‖^2) y e|}
  have hm : MeasurableSet S := by
    unfold S
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun e ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_openPathEdgeScore _ e))
  have ht := openRightIncrement_score_tail k n hz hu
  rw [openRightIncrement_event_mass k z hm,mul_comm (openPinnedProfilePartition k n z)] at ht
  obtain ⟨hp,hf⟩ := openPinnedProfilePartition_pos_ne_top k n z
  exact (ENNReal.mul_le_mul_iff_left hp.ne' hf).mp ht

end NHBandPoisson
