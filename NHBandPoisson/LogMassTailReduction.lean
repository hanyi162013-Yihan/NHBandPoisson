module

public import NHBandPoisson.LogMassIntensity
public import NHBandPoisson.MassOnlyReduction
public import NHBandPoisson.IncrementMeasure

/-! Transfer a finite log-density tail to the marked-eigenline mass event. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- In pinned log coordinates, some pair of blocks differs by more than r. -/
def profileLogRangeBad (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) :=
  ⋃ b : Fin (k + 1), ⋃ c : Fin (k + 1),
    {y | r < pinnedRealProfile y b - pinnedRealProfile y c}

theorem measurableSet_profileLogRangeBad (k : ℕ) (r : ℝ) :
    MeasurableSet (profileLogRangeBad k r) := by
  have h : Continuous (pinnedRealProfile (k := k)) := continuous_const.finCons continuous_id
  apply MeasurableSet.iUnion
  intro b
  apply MeasurableSet.iUnion
  intro c
  exact measurableSet_lt measurable_const
    ((((continuous_apply b).comp h).sub ((continuous_apply c).comp h))).measurable

private theorem mem_massRangeMarks_iff_logRange {W k : ℕ} {P : BandMatrix W (k + 1)}
    (hP : ∀ b, 0 < markedBlockMass P b) (r : ℝ) :
    P ∈ massRangeMarks r ↔ markedLogMassProfile P ∈ profileLogRangeBad k r := by
  have hlog (b : Fin (k + 1)) : pinnedRealProfile (markedLogMassProfile P) b =
      Real.log (markedBlockMass P b) - Real.log (markedBlockMass P 0) := by
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · simp
    · rfl
  simp only [massRangeMarks, profileLogRangeBad, Set.mem_iUnion, Set.mem_ofPred_eq]
  apply exists_congr
  intro b
  apply exists_congr
  intro c
  rw [hlog b, hlog c, show
    (Real.log (markedBlockMass P b) - Real.log (markedBlockMass P 0)) -
      (Real.log (markedBlockMass P c) - Real.log (markedBlockMass P 0)) =
    Real.log (markedBlockMass P b) - Real.log (markedBlockMass P c) by ring]
  rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) (hP c)) (hP b),
    Real.log_mul (Real.exp_ne_zero _) (hP c).ne', Real.log_exp]
  exact lt_sub_iff_add_lt.symm

private theorem ae_counting_markedBlockMass_pos {W k : ℕ} (hW : 0 < W) (hℓ : 4 ≤ k + 1) :
    ∀ᵐ p ∂rightEigenpairCountingMeasure W (k + 1), ∀ b, 0 < markedBlockMass p.2 b := by
  unfold rightEigenpairCountingMeasure
  rw [ae_finsetSum_measure_iff]
  intro j _
  have hs : MeasurableSet {p : EigenpairMark W (k + 1) | ∀ b, 0 < markedBlockMass p.2 b} := by
    have he : {p : EigenpairMark W (k + 1) | ∀ b, 0 < markedBlockMass p.2 b} =
        ⋂ b : Fin (k + 1), {p | 0 < markedBlockMass p.2 b} := by ext p; simp
    rw [he]
    exact MeasurableSet.iInter fun b ↦ measurableSet_lt measurable_const
      ((continuous_markedBlockMass b).measurable.comp measurable_snd)
  apply (ae_map_iff (measurable_indexedRightEigenpair j).aemeasurable hs).2
  filter_upwards [ae_charpoly_separable (ℓ := k + 1) hW, ae_unit_rightEigenpair_coords_ne_zero hW hℓ] with A hA hg
  obtain ⟨v, hv, he, hP⟩ := orderedRightLine_spec hA j
  intro b
  change 0 < markedBlockMass (orderedRightLine A j) b
  rw [hP, markedBlockMass_lineProjector]
  exact blockMass_pos_of_coords_ne_zero hW v (hg _ _ hv he) b

theorem measurableSet_massRangeMarks {W ℓ : ℕ} (r : ℝ) :
    MeasurableSet (massRangeMarks (W := W) (ℓ := ℓ) r) :=
  MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun c ↦
    measurableSet_lt ((continuous_const.mul (continuous_markedBlockMass c)).measurable)
      (continuous_markedBlockMass b).measurable

/-- Read the actual mass-ratio event using the log profile density. -/
theorem rightEigenpairCountingMeasure_massRange (n k : ℕ) (hℓ : 4 ≤ k + 1)
    {s : Set ℂ} (hs : MeasurableSet s) (r : ℝ) :
    rightEigenpairCountingMeasure (n + 2) (k + 1) (s ×ˢ massRangeMarks r) =
      pinnedChartMassConstant n k * ∫⁻ z in s, ∫⁻ y in profileLogRangeBad k r, logProfileWeight n k (z, y) := by
  let T : Set (EigenpairMark (n + 2) (k + 1)) := s ×ˢ massRangeMarks r
  let S := s ×ˢ profileLogRangeBad k r
  let F : ℂ × (Fin k → ℝ) → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  let μ := rightEigenpairCountingMeasure (n + 2) (k + 1)
  have hT : MeasurableSet T := hs.prod (measurableSet_massRangeMarks r)
  have hR : MeasurableSet (profileLogRangeBad k r) := measurableSet_profileLogRangeBad k r
  have hF : Measurable F := measurable_const.indicator (hs.prod hR)
  have htest : ∀ᵐ p ∂μ, T.indicator (fun _ ↦ (1 : ℝ≥0∞)) p = F (p.1, markedLogMassProfile p.2) := by
    filter_upwards [ae_counting_markedBlockMass_pos (W := n + 2) (by omega) hℓ] with p hp
    have he : p ∈ T ↔ (p.1, markedLogMassProfile p.2) ∈ S :=
      and_congr_right fun _ ↦ mem_massRangeMarks_iff_logRange hp r
    dsimp only [F]
    by_cases h : p ∈ T
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt he.mpr h)]
  change μ T = _
  rw [← one_mul (μ T), ← lintegral_indicator_const hT,
    lintegral_congr_ae htest, lintegral_countingMeasure_logMassDensity n k hℓ hF,
    ← lintegral_indicator hs]
  congr 1
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ s
  · rw [Set.indicator_of_mem hz, ← lintegral_indicator hR]
    apply lintegral_congr
    intro y
    dsimp only [F]
    by_cases hy : y ∈ profileLogRangeBad k r
    · rw [Set.indicator_of_mem (show (z, y) ∈ S from ⟨hz, hy⟩), Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem (show (z, y) ∉ S from fun h ↦ hy h.2),
        Set.indicator_of_notMem hy, mul_zero]
  · rw [Set.indicator_of_notMem hz, ← lintegral_zero (μ := (volume : Measure (Fin k → ℝ)))]
    apply lintegral_congr
    intro y
    dsimp only [F]
    rw [Set.indicator_of_notMem (show (z, y) ∉ S from fun h ↦ hz h.1), mul_zero]

/-- A uniform relative tail for the true log-profile density bounds the
joint probability of the marked mass-range event in a spectral set. -/
theorem rightEigenpairIntensity_massRange_le_of_density (n k : ℕ) (hℓ : 4 ≤ k + 1)
    {s : Set ℂ} (hs : MeasurableSet s) (r : ℝ) {c : ℝ≥0∞}
    (h : ∀ z ∈ s, (∫⁻ y in profileLogRangeBad k r, logProfileWeight n k (z, y)) ≤
      c * ∫⁻ y, logProfileWeight n k (z, y)) :
    rightEigenpairIntensity (n + 2) (k + 1) (s ×ˢ massRangeMarks r) ≤ c := by
  let μ := rightEigenpairCountingMeasure (n + 2) (k + 1)
  let C := pinnedChartMassConstant n k
  let Z (z : ℂ) := ∫⁻ y : Fin k → ℝ, logProfileWeight n k (z, y)
  have hZ : Measurable Z := (measurable_logProfileWeight n k).lintegral_prod_right'
  have huniv : μ Set.univ = C * ∫⁻ z, Z z := by
    have h1 := lintegral_countingMeasure_logMassDensity n k hℓ
      (measurable_const : Measurable (fun _ : ℂ × (Fin k → ℝ) ↦ (1 : ℝ≥0∞)))
    simpa only [lintegral_const, one_mul, mul_one] using h1
  have hW : 0 < n + 2 := by omega
  have hk : 0 < k + 1 := by omega
  have htail : μ (s ×ˢ massRangeMarks r) ≤ c * μ Set.univ := calc
    _ = C * ∫⁻ z in s, ∫⁻ y in profileLogRangeBad k r, logProfileWeight n k (z, y) :=
      rightEigenpairCountingMeasure_massRange n k hℓ hs r
    _ ≤ C * ∫⁻ z in s, c * Z z := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact setLIntegral_mono' hs h
    _ = C * (c * ∫⁻ z in s, Z z) := by rw [lintegral_const_mul _ hZ]
    _ ≤ C * (c * ∫⁻ z, Z z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le) zero_le
    _ = _ := by rw [huniv]; ac_rfl
  change rightEigenpairCountingMeasure (n + 2) (k + 1) _ ≤
    c * rightEigenpairCountingMeasure (n + 2) (k + 1) Set.univ at htail
  rw [rightEigenpairCountingMeasure_eq hW hk, rightEigenpairCountingMeasure_univ, mul_comm c] at htail
  let N : ℝ≥0∞ := ((n + 2) * (k + 1) : ℕ)
  have hN : N ≠ 0 := by
    unfold N
    exact_mod_cast (Nat.mul_pos hW hk).ne'
  have hN' : N ≠ ∞ := ENNReal.natCast_ne_top _
  change N * rightEigenpairIntensity (n + 2) (k + 1) (s ×ˢ massRangeMarks r) ≤ N * c at htail
  have he := mul_le_mul_of_nonneg_left htail (show 0 ≤ N⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hN hN', one_mul] using he

end NHBandPoisson
