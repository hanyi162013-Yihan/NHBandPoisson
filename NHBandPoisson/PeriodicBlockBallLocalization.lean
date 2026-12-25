module

public import NHBandPoisson.BulkWindowEigenlineLocalization

/-! The periodic localization proof preserves the block ball that
already appears in the normalized log-mass profile. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

def periodicLocalizationBlockRadius (W : ℕ) (ε : ℝ) : ℕ :=
  4*profileLocalizationRadius W ε

def periodicBlockBallLocalizedMarks (W L : ℕ) (ε : ℝ) : Set (BandMatrix W L) :=
  if h : L≠0 then
    letI : NeZero L := ⟨h⟩
    {P | ∃ c : Fin L,1-ε≤∑ b∈cyclicBlockBall c (periodicLocalizationBlockRadius W ε),markedBlockMass P b}
  else univ

theorem measurableSet_periodicBlockBallLocalizedMarks (W L : ℕ) (ε : ℝ) :
    MeasurableSet (periodicBlockBallLocalizedMarks W L ε) := by
  classical
  by_cases h : L=0
  · simp [periodicBlockBallLocalizedMarks,h]
  · let : NeZero L := ⟨h⟩
    rw [periodicBlockBallLocalizedMarks,dite_eq_left h]
    change MeasurableSet {P : BandMatrix W L |
      ∃ c : Fin L,1-ε≤∑ b∈cyclicBlockBall c (periodicLocalizationBlockRadius W ε),markedBlockMass P b}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun c ↦ measurableSet_le measurable_const
      (continuous_finsetSum _ (fun b _ ↦ continuous_markedBlockMass b)).measurable

theorem mem_periodicBlockBallLocalizedMarks_iff (W L : ℕ) [NeZero L] (ε : ℝ) (P : BandMatrix W L) :
    P∈periodicBlockBallLocalizedMarks W L ε ↔
      ∃ c : Fin L,1-ε≤∑ b∈cyclicBlockBall c (periodicLocalizationBlockRadius W ε),markedBlockMass P b := by
  rw [periodicBlockBallLocalizedMarks,dite_eq_left (NeZero.ne L)]
  rfl

theorem map_pinnedLineChartLaw_separatedLogMassProfile (m n : ℕ) (hL : 4≤n+1) (z : ℂ)
    (hz : ‖z‖≤1) :
    (pinnedLineChartLaw m n z).map separatedLogMassProfile=pinnedLogProfileLaw m n z := by
  apply Measure.ext
  intro B hB
  let f : (Fin n→ℝ) → ℝ≥0∞ := B.indicator (fun _ ↦ 1)
  let B' := (separatedLogMassProfile : FreeBlockChart m n → Fin n → ℝ) ⁻¹' B
  have hf : Measurable f := measurable_const.indicator hB
  have hF := measurable_separatedLogMassProfile m n
  have hB' : MeasurableSet B' := hF hB
  have h := lintegral_pinnedLineChartLaw_profile m n (by omega) z hz hf
  have he (p : FreeBlockChart m n) : f (separatedLogMassProfile p)=B'.indicator (fun _ ↦ (1:ℝ≥0∞)) p := by
    by_cases hp : separatedLogMassProfile p∈B <;> simp [f,B',hp]
  simp_rw [he,lintegral_indicator_const hB',one_mul] at h
  change (pinnedLineChartLaw m n z) B'=
    (∫⁻ x,B.indicator (fun _ ↦ (1:ℝ≥0∞)) x ∂pinnedLogProfileLaw m n z) at h
  rw [lintegral_indicator_const hB,one_mul] at h
  rw [Measure.map_apply hF hB]
  exact h

theorem rightPointwiseEigenlineKernel_blockBallLocalized (m n : ℕ) (hn : 4≤n+1) (z : ℂ)
    (hz : ‖z‖≤1) {ε : ℝ} (hε : 0<ε) :
    ENNReal.ofReal (1-ε)≤rightPointwiseEigenlineKernel m n z (periodicBlockBallLocalizedMarks (m+1) (n+1) ε) := by
  let μ := pinnedLineChartLaw m n z
  let G := profileLocalized n (profileLocalizationRadius (m+1) ε) ε
  let S := periodicBlockBallLocalizedMarks (m+1) (n+1) ε
  have hF := measurable_separatedLogMassProfile m n
  have hG : MeasurableSet G := measurableSet_profileLocalized n (profileLocalizationRadius (m+1) ε) ε
  have hS := measurableSet_periodicBlockBallLocalizedMarks (m+1) (n+1) ε
  have hP : densityPartition volume (pinnedLineSliceDensity m n) z≠0 := by
    rw [pinnedLineSlicePartition_eq]
    exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero m n) (pinnedProfilePartition_pos m n (by omega) z hz).ne'
  have hAc : μ ≪ volume := by
    change normalizedDensityMeasure volume (pinnedLineSliceDensity m n) 0 z ≪ volume
    rw [normalizedDensityMeasure,ite_eq_right hP]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hf : ∀ᵐ q ∂μ,q ∈ separatedLogMassProfile ⁻¹' G → q ∈ freeBlockChartLine ⁻¹' S := by
    filter_upwards [hAc.ae_le (ae_blockMass_freeBlockChartVector_pos m n)] with q hq
    rintro ⟨c,hc⟩
    change freeBlockChartLine q ∈ periodicBlockBallLocalizedMarks (m+1) (n+1) ε
    apply (mem_periodicBlockBallLocalizedMarks_iff _ _ _ _).mpr
    refine ⟨c,?_⟩
    rw [normalizedProfileShare_eq_sum] at hc
    simpa only [periodicLocalizationBlockRadius,normalizedProfileBlockMass_eq_freeBlockChartLine q hq] using hc
  calc
    _≤pinnedLogProfileLaw m n z G := pinnedLogProfileLaw_localized m n hn z hz hε
    _=μ (separatedLogMassProfile ⁻¹' G) := by
      rw [← map_pinnedLineChartLaw_separatedLogMassProfile m n hn z hz,Measure.map_apply hF hG]
    _≤μ (freeBlockChartLine ⁻¹' S) := measure_mono_ae hf
    _=_ := by
      rw [rightPointwiseEigenlineKernel,Kernel.map_apply _ measurable_freeBlockChartLine,
        Measure.map_apply measurable_freeBlockChartLine hS]

theorem matrixLaw_blockBallWindowLocalizationFailureBound :
    BandWindowLocalizationFailureBound matrixLaw periodicBlockBallLocalizedMarks := by
  intro W L hW hL
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show W≠0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
  intro s z B hB hU ε hε hε'
  let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
  let S := periodicBlockBallLocalizedMarks (m+1) (n+1) ε
  have hMeas : MeasurableSet U := ((measurable_id.sub_const z).const_mul (s:ℂ)) hB
  have hS := measurableSet_periodicBlockBallLocalizedMarks (m+1) (n+1) ε
  let : IsMarkovKernel (rightPointwiseEigenlineKernel m n) := isMarkovKernel_rightPointwiseEigenlineKernel m n hL
  let : IsMarkovKernel (leftPointwiseEigenlineKernel m n) := isMarkovKernel_leftPointwiseEigenlineKernel m n hL
  have hD := (measurable_const (a:=pinnedChartMassConstantWidth m n)).mul (measurable_pinnedProfilePartition m n)
  have hR : rightEigenpairCountingMeasure (m+1) (n+1) (U ×ˢ Sᶜ)≤
      ENNReal.ofReal ε*rightEigenpairCountingMeasure (m+1) (n+1) (U ×ˢ univ) :=
    count_measure_prod_le_of_pointwise (g:=id) measurable_id hD
      (lintegral_countingMeasure_rightPointwiseEigenlineKernel m n hL) hMeas hS (by linarith)
      (fun q hq ↦ rightPointwiseEigenlineKernel_blockBallLocalized m n hL q (hU q hq) hε)
  have hLft : leftEigenpairCountingMeasure (m+1) (n+1) (U ×ˢ Sᶜ)≤
      ENNReal.ofReal ε*leftEigenpairCountingMeasure (m+1) (n+1) (U ×ˢ univ) :=
    count_measure_prod_le_of_pointwise (g:=Complex.conjCLE) Complex.conjCLE.continuous.measurable hD
      (lintegral_countingMeasure_leftPointwiseEigenlineKernel m n hL) hMeas hS (by linarith)
      (fun q hq ↦ rightPointwiseEigenlineKernel_blockBallLocalized m n hL (Complex.conjCLE q)
        (by simpa using hU q hq) hε)
  exact measureReal_eigenlineWindowFailures_le _ s z hB hS hε.le hR hLft

end NHBandPoisson
