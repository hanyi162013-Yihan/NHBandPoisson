module

public import NHBandPoisson.GibbsSharpRangeComparison
public import NHBandPoisson.TheoremOneOne
public import NHBandPoisson.LeftEigenlineKernel
public import NHBandPoisson.ProfileKernelPositiveMass

/-! Lemma 2.3 for the actual periodic left and right conditional
eigenline laws. The density estimate uses the sum of squared increments
for the score remainder. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

theorem markedLogMassProfile_freeBlockChartLine {m n : ℕ} (p : FreeBlockChart m n)
    (hp : ∀ b,0<blockMass (freeBlockChartVector p) b) :
    markedLogMassProfile (freeBlockChartLine p)=separatedLogMassProfile p := by
  let v := freeBlockChartVector p
  have hv : 0<totalMass v := totalMass_pos (freeBlockChartVector_ne_zero p)
  have hb (b : Fin (n+1)) : markedBlockMass (freeBlockChartLine p) b=blockMass v b/totalMass v := by
    rw [freeBlockChartLine,markedBlockMass_lineProjector,
      blockMass_unitLineRepresentative (freeBlockChartVector_ne_zero p)]
  rw [separatedLogMassProfile_freeBlockChartVector]
  funext j
  unfold markedLogMassProfile logMassProfile
  rw [hb,hb,Real.log_div (hp j.succ).ne' hv.ne',Real.log_div (hp 0).ne' hv.ne']
  ring

/-- The pointwise right eigenline kernel pushes forward to the pinned
log-mass profile law throughout the bulk. -/
theorem map_rightPointwiseEigenlineKernel_markedLogMassProfile (m n : ℕ) (hn : 4 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (rightPointwiseEigenlineKernel m n z).map markedLogMassProfile = pinnedLogProfileLaw m n z := by
  ext A hA
  let f : (Fin n → ℝ) → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hA
  have hP : densityPartition volume (pinnedLineSliceDensity m n) z ≠ 0 := by
    rw [pinnedLineSlicePartition_eq]
    exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero m n)
      (pinnedProfilePartition_pos_allSpectral m n hn z).ne'
  have hAC : pinnedLineChartLaw m n z ≪ (volume : Measure (FreeBlockChart m n)) := by
    change normalizedDensityMeasure volume (pinnedLineSliceDensity m n) 0 z ≪ _
    rw [normalizedDensityMeasure, ite_eq_right hP]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hEq : (∫⁻ p, f (markedLogMassProfile (freeBlockChartLine p)) ∂pinnedLineChartLaw m n z) =
      ∫⁻ p, f (separatedLogMassProfile p) ∂pinnedLineChartLaw m n z := by
    apply lintegral_congr_ae
    filter_upwards [hAC.ae_le (ae_blockMass_freeBlockChartVector_pos m n)] with p hp
    rw [markedLogMassProfile_freeBlockChartLine p hp]
  calc
    _ = ∫⁻ x, f x ∂(rightPointwiseEigenlineKernel m n z).map markedLogMassProfile := by
      simp only [f, lintegral_indicator_const hA, one_mul]
    _ = ∫⁻ P, f (markedLogMassProfile P) ∂rightPointwiseEigenlineKernel m n z :=
      lintegral_map hf measurable_markedLogMassProfile
    _ = ∫⁻ p, f (markedLogMassProfile (freeBlockChartLine p)) ∂pinnedLineChartLaw m n z := by
      exact Kernel.lintegral_map _ measurable_freeBlockChartLine _ (hf.comp measurable_markedLogMassProfile)
    _ = ∫⁻ p, f (separatedLogMassProfile p) ∂pinnedLineChartLaw m n z := hEq
    _ = _ := by
      rw [lintegral_pinnedLineChartLaw_profile m n (by omega) z hz hf]
      simp only [f, lintegral_indicator_const hA, one_mul]

/-- At line marks with positive block masses the ratio event is
the event that the range of the logarithms exceeds the threshold. -/
theorem mem_massRangeMarks_iff_logMassDiff {W ℓ : ℕ} {P : BandMatrix W ℓ}
    (hP : ∀ b,0<markedBlockMass P b) (r : ℝ) :
    P∈massRangeMarks r ↔ ∃ b c, r<Real.log (markedBlockMass P b)-Real.log (markedBlockMass P c) := by
  simp only [massRangeMarks,Set.mem_iUnion,Set.mem_ofPred_eq]
  apply exists_congr
  intro b
  apply exists_congr
  intro c
  rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) (hP c)) (hP b),
    Real.log_mul (Real.exp_ne_zero _) (hP c).ne', Real.log_exp]
  exact lt_sub_iff_add_lt.symm

theorem rightPointwiseEigenlineKernel_massRange_eq_logProfile (m n : ℕ) (hℓ : 4≤n+1)
    (z : ℂ) (hz : ‖z‖≤1) (r : ℝ) :
    rightPointwiseEigenlineKernel m n z (massRangeMarks r)=
      pinnedLogProfileLaw m n z (profileLogRangeBad n r) := by
  let S := massRangeMarks (W := m+1) (ℓ := n+1) r
  let A := profileLogRangeBad n r
  let f : (Fin n → ℝ) → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  let g : BandMatrix (m+1) (n+1) → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hS : MeasurableSet S := measurableSet_massRangeMarks r
  have hA : MeasurableSet A := measurableSet_profileLogRangeBad n r
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable g := measurable_const.indicator hS
  have hP : densityPartition volume (pinnedLineSliceDensity m n) z≠0 := by
    rw [pinnedLineSlicePartition_eq]
    exact mul_ne_zero (pinnedChartMassConstantWidth_ne_zero m n)
      (pinnedProfilePartition_pos_allSpectral m n hℓ z).ne'
  have hAC : pinnedLineChartLaw m n z ≪ (volume : Measure (FreeBlockChart m n)) := by
    change normalizedDensityMeasure volume (pinnedLineSliceDensity m n) 0 z ≪ _
    rw [normalizedDensityMeasure,ite_eq_right hP]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hEq : (∫⁻ p,g (freeBlockChartLine p) ∂pinnedLineChartLaw m n z)=
      ∫⁻ p,f (separatedLogMassProfile p) ∂pinnedLineChartLaw m n z := by
    apply lintegral_congr_ae
    filter_upwards [hAC.ae_le (ae_blockMass_freeBlockChartVector_pos m n)] with p hp
    have hb (i : Fin (n+1)) : 0<markedBlockMass (freeBlockChartLine p) i := by
      rw [freeBlockChartLine,markedBlockMass_lineProjector,
        blockMass_unitLineRepresentative (freeBlockChartVector_ne_zero p)]
      exact div_pos (hp i) (totalMass_pos (freeBlockChartVector_ne_zero p))
    have hProfile (i : Fin (n+1)) : pinnedRealProfile (separatedLogMassProfile p) i =
        Real.log (markedBlockMass (freeBlockChartLine p) i)-
          Real.log (markedBlockMass (freeBlockChartLine p) 0) := by
      rw [← markedLogMassProfile_freeBlockChartLine p hp]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · rfl
    have hMem : freeBlockChartLine p∈S ↔ separatedLogMassProfile p∈A := by
      unfold S A
      rw [mem_massRangeMarks_iff_logMassDiff hb]
      simp only [profileLogRangeBad,Set.mem_iUnion,Set.mem_ofPred_eq]
      apply exists_congr
      intro i
      apply exists_congr
      intro j
      rw [hProfile i,hProfile j]
      rw [show (Real.log (markedBlockMass (freeBlockChartLine p) i)-
          Real.log (markedBlockMass (freeBlockChartLine p) 0))-
        (Real.log (markedBlockMass (freeBlockChartLine p) j)-
          Real.log (markedBlockMass (freeBlockChartLine p) 0))=
        Real.log (markedBlockMass (freeBlockChartLine p) i)-
          Real.log (markedBlockMass (freeBlockChartLine p) j) by ring]
    by_cases h : freeBlockChartLine p∈S
    · simp only [g,f,Set.indicator_of_mem h,Set.indicator_of_mem (hMem.mp h)]
    · simp only [g,f,Set.indicator_of_notMem h,Set.indicator_of_notMem (mt hMem.mpr h)]
  calc
    _ = ∫⁻ P,g P ∂rightPointwiseEigenlineKernel m n z := by
      simp only [g,lintegral_indicator_const hS,one_mul]
      rfl
    _ = ∫⁻ p,g (freeBlockChartLine p) ∂pinnedLineChartLaw m n z := by
      rw [rightPointwiseEigenlineKernel,Kernel.lintegral_map _ measurable_freeBlockChartLine _ hg]
    _ = ∫⁻ p,f (separatedLogMassProfile p) ∂pinnedLineChartLaw m n z := hEq
    _ = _ := by
      rw [lintegral_pinnedLineChartLaw_profile m n (by omega) z hz hf]
      simp only [f,lintegral_indicator_const hA,one_mul]
      rfl

private theorem pinnedLogProfileLaw_range_le_of_weight
    (m n : ℕ) (hℓ : 4≤n+1) (z : ℂ) (r : ℝ) {c : ℝ≥0∞}
    (h : (∫⁻ x in profileLogRangeBad n r,logProfileWeightWidth m n (z,x))≤
      c*pinnedProfilePartition m n z) :
    pinnedLogProfileLaw m n z (profileLogRangeBad n r)≤c := by
  let A := profileLogRangeBad n r
  let f : (Fin n → ℝ) → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  let Z := pinnedProfilePartition m n z
  have hA : MeasurableSet A := measurableSet_profileLogRangeBad n r
  have hf : Measurable f := measurable_const.indicator hA
  have hg (x : Fin n → ℝ) :
      logProfileWeightWidth m n (z,x)*f x=A.indicator (fun y ↦ logProfileWeightWidth m n (z,y)) x := by
    by_cases hx : x∈A
    · simp only [f,Set.indicator_of_mem hx,mul_one]
    · simp only [f,Set.indicator_of_notMem hx,mul_zero]
  have hInt := lintegral_logProfileWeight_eq_partition_mul m n hℓ z hf
  simp_rw [hg] at hInt
  rw [lintegral_indicator hA] at hInt
  simp only [f,lintegral_indicator_const hA,one_mul] at hInt
  have h₁ : Z*pinnedLogProfileLaw m n z A≤Z*c := by
    rw [mul_comm Z c]
    exact hInt.symm.le.trans h
  exact (ENNReal.mul_le_mul_iff_right (pinnedProfilePartition_pos_allSpectral m n hℓ z).ne'
    (pinnedProfilePartition_ne_top m n hℓ z)).mp h₁

/-- **Lemma 2.3.** At any bulk point the logarithmic block-mass range
of either conditional eigenline has polynomially small tails at
the scale (sqrt{ell log(Well)/W}). -/
theorem lemma2_3 {δ D : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hD : 0<D) :
    ∃ (C : ℝ) (W₀ : ℕ), 0<C ∧ ∀ (m n : ℕ), W₀≤m+1 → 4≤n+1 → n+1≤m+1 →
      ∀ z∈bulk δ,
      let r := logMassScale C (m+1) (n+1)
      let p := ENNReal.ofReal ((((m+1)*(n+1):ℕ):ℝ)^(-D))
      rightPointwiseEigenlineKernel m n z (massRangeMarks r)≤p ∧
        leftPointwiseEigenlineKernel m n z (massRangeMarks r)≤p := by
  obtain ⟨η,L,P,W₀,hη,hL,hP,hJac⟩ := polynomialRingPrefactorComparison δ hδ hδ'
  obtain ⟨C,W₁,hC,hTail⟩ := exists_gibbsComparison_sharpRangeTail hδ hδ'.le hL hη hD hP
  refine ⟨C,max 2 (max W₀ W₁),hC,?_⟩
  intro m n hW hℓ hℓW z hz
  obtain ⟨k,hk⟩ : ∃ k : ℕ, m=k+1 := ⟨m-1,by omega⟩
  subst m
  have hWidth₀ := (le_max_left W₀ W₁).trans ((le_max_right 2 (max W₀ W₁)).trans hW)
  have hWidth₁ := (le_max_right W₀ W₁).trans ((le_max_right 2 (max W₀ W₁)).trans hW)
  let r := logMassScale C (k+2) (n+1)
  let p := ENNReal.ofReal ((((k+2)*(n+1):ℕ):ℝ)^(-D))
  have hRight (w : ℂ) (hw : w∈bulk δ) :
      rightPointwiseEigenlineKernel (k+1) n w (massRangeMarks r)≤p := by
    have hwq : ‖w‖^2≤1-δ := hw
    have hw₁ : ‖w‖≤1 := by nlinarith only [hwq,hδ,norm_nonneg w]
    obtain ⟨H,hH,hLip,hFG,hGF⟩ := hJac k n hWidth₀ hℓ hℓW w hw
    obtain ⟨h1,h2⟩ := ringProfileWeight_compare_of_jacobian k n w hFG hGF
    have h := hTail (k+2) n hWidth₁ hℓ hℓW (‖w‖^2) (sq_nonneg _) hwq
      hH (measurable_ringProfileWeight k n w) hLip h1 h2
    have hLog := ringProfileWeight_tail_to_logProfileWeight k n w r h
    rw [rightPointwiseEigenlineKernel_massRange_eq_logProfile (k+1) n hℓ w hw₁]
    exact pinnedLogProfileLaw_range_le_of_weight (k+1) n hℓ w r hLog
  refine ⟨hRight z hz,?_⟩
  change rightPointwiseEigenlineKernel (k+1) n (Complex.conjCLE z) (massRangeMarks r)≤p
  exact hRight (Complex.conjCLE z) (by simpa [bulk] using hz)

end NHBandPoisson
