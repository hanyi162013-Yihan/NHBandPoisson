module

public import NHBandPoisson.UnitIntervalNormalizedMassGaps
public import NHBandPoisson.CriticalRingBlockEquidistribution
public import NHBandPoisson.WeakLimitShrinkingLowerTail

/-! At a positive critical ratio, both the relative participation and
the entropy deficit stay above any vanishing gap from their flat values. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def blockMassStatisticsGap (x : ℝ × ℝ) : ℝ := min (x.1 - 1) x.2

theorem continuous_blockMassStatisticsGap : Continuous blockMassStatisticsGap :=
  (continuous_fst.sub continuous_const).min continuous_snd

theorem ae_blockMassStatisticsGap_pos_of_absolutelyContinuous_normalizedBridge
    {ratio : ℝ} (hRatio : 0 < ratio) {R : Measure C(unitInterval, ℝ)}
    (hR : R ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath (Real.sqrt ratio)) : Measure C(unitInterval, ℝ))) :
    ∀ᵐ f ∂R, 0 < blockMassStatisticsGap (unitIntervalMassStatistics f) := by
  let X := C(unitInterval, ℝ)
  let Q := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
  let G := unitIntervalNormalizedExponentialPath (Real.sqrt ratio)
  have hG : Measurable G := (continuous_unitIntervalNormalizedExponentialPath _).measurable
  have hOne : (Q.map G : Measure X) {1} = 0 :=
    measure_singleton_one_eq_zero_of_absolutelyContinuous_normalizedBridge hRatio Measure.AbsolutelyContinuous.rfl
  have hNot : ∀ᵐ f ∂(Q.map G : Measure X), f ≠ 1 :=
    (measure_eq_zero_iff_ae_notMem.mp hOne).mono fun _ h hf ↦ h (mem_singleton_iff.mpr hf)
  rw [ProbabilityMeasure.toMeasure_map] at hNot
  have hLift : ∀ᵐ f ∂(Q : Measure X), G f ≠ 1 :=
    (ae_map_iff hG.aemeasurable (measurableSet_singleton (1 : X)).compl).mp hNot
  have hSet : MeasurableSet {f : X | 0 < blockMassStatisticsGap (unitIntervalMassStatistics f)} :=
    measurableSet_lt measurable_const
      (continuous_blockMassStatisticsGap.comp continuous_unitIntervalMassStatistics).measurable
  apply hR.ae_le
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff hG.aemeasurable hSet).mpr
  filter_upwards [hLift] with f hf
  have h := unitIntervalMassStatistics_gaps_pos (G f)
    (fun t ↦ (unitIntervalNormalizedExponentialPath_pos _ f t).le)
    (unitIntervalPathMean_normalizedExponentialPath _ f) hf
  exact lt_min (sub_pos.mpr h.1) h.2

def ringBlockMassSmallStatisticsGap (k : ℕ) (ε : ℝ) : Set (RingIncrements (k + 1)) :=
  {y | let p := normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y)
       let M : ℝ := (k + 1 : ℕ)
       M * (∑ j, p j ^ 2) ≤ 1 + ε ∨ (∑ j, p j * Real.log (M * p j)) ≤ ε}

theorem tendsto_ringBlockMassSmallStatisticsGap_of_subseqLimits
    (m k : ℕ → ℕ) (hK : Tendsto k atTop atTop)
    (P : ∀ n, ProbabilityMeasure (RingIncrements (k n + 1)))
    {ratio : ℝ} (hRatio : 0 < ratio)
    (hP : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ R : ProbabilityMeasure C(unitInterval, ℝ),
        Tendsto ((fun n ↦ (P n).map (ringScaledBlockMassReadout (k n + 1) ((m n + 2 : ℕ) : ℝ))) ∘ ψ ∘ φ)
          atTop (𝓝 R) ∧ (R : Measure C(unitInterval, ℝ)) ≪
            ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
              (unitIntervalNormalizedExponentialPath (Real.sqrt ratio)) : Measure C(unitInterval, ℝ)))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSmall : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n : Measure (RingIncrements (k n + 1))).real
      (ringBlockMassSmallStatisticsGap (k n) (ε n))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let ℓ (n : ℕ) := k n + 1
  let X := C(unitInterval, ℝ)
  let F (n : ℕ) := ringScaledBlockMassReadout (ℓ n) (W n)
  let S (n : ℕ) := (P n).map (F n)
  let M (n : ℕ) := ((S n).map (ringBlockMassStatistics (ℓ n))).map blockMassStatisticsGap
  have hF (n : ℕ) : Measurable (F n) :=
    (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable
  have hStats (n : ℕ) : Measurable (ringBlockMassStatistics (ℓ n)) :=
    (continuous_ringBlockMassStatistics _).measurable
  have hG := continuous_blockMassStatisticsGap.measurable
  have hM (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ Q : ProbabilityMeasure ℝ,
        Tendsto (M ∘ ψ ∘ φ) atTop (𝓝 Q) ∧ (Q : Measure ℝ) (Iic (0 : ℝ)) = 0 := by
    obtain ⟨φ, hφ, R, hR, hAC⟩ := hP ψ hψ
    let Q := (R.map unitIntervalMassStatistics).map blockMassStatisticsGap
    have hLen : Tendsto (ℓ ∘ ψ ∘ φ) atTop atTop :=
      (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK).comp (hψ.comp hφ).tendsto_atTop
    have hStatsLim := tendsto_ringBlockMassStatisticsLaw_of_massPathLaw (ℓ ∘ ψ ∘ φ)
      (fun n ↦ Nat.succ_pos _) hLen hR
    refine ⟨φ, hφ, Q, (ProbabilityMeasure.continuous_map continuous_blockMassStatisticsGap).continuousAt.tendsto.comp
      hStatsLim, ?_⟩
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    have h := continuous_unitIntervalMassStatistics.measurable
    rw [Measure.map_map hG h, Measure.map_apply (hG.comp h) measurableSet_Iic]
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact (ae_blockMassStatisticsGap_pos_of_absolutelyContinuous_normalizedBridge hRatio hAC).mono
      fun _ hPos ↦ not_le.mpr hPos
  refine (tendsto_measureReal_Iic_of_subseq_weakLimits_Iic_eq_zero M 0 hSmall hε hM).congr fun n ↦ ?_
  have hW : 0 < W n := by dsimp [W]; positivity
  simp only [M, S, ProbabilityMeasure.toMeasure_map, zero_add]
  rw [Measure.map_map hG (hStats n), Measure.map_map (hG.comp (hStats n)) (hF n),
    map_measureReal_apply ((hG.comp (hStats n)).comp (hF n)) measurableSet_Iic]
  congr 1
  ext y
  change blockMassStatisticsGap (ringBlockMassStatistics (ℓ n) (F n y)) ≤ ε n ↔
    y ∈ ringBlockMassSmallStatisticsGap (k n) (ε n)
  rw [show ringBlockMassStatistics (ℓ n) (F n y) = _ from
    ringBlockMassStatistics_ringScaledBlockMassReadout (k n) hW y,
    blockMassStatisticsGap, min_le_iff, sub_le_iff_le_add, add_comm (ε n) 1]
  rfl

theorem tendsto_right_left_blockMassSmallStatisticsGap_of_positive_ratio
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSmall : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
      Measure (RingIncrements (k n + 1))).real (ringBlockMassSmallStatisticsGap (k n) (ε n))) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
      Measure (RingIncrements (k n + 1))).real (ringBlockMassSmallStatisticsGap (k n) (ε n))) atTop (𝓝 0) := by
  obtain ⟨_, _, hRight⟩ := exists_comparison_rightEigenlineScaledBlockMassPath_subsequences
    m k z hk hK hz hWidth hRatioPos.le hB hRatio hEnergy
  obtain ⟨_, _, hLeft⟩ := exists_comparison_leftEigenlineScaledBlockMassPath_subsequences
    m k z hk hK hz hWidth hRatioPos.le hB hRatio hEnergy
  refine ⟨tendsto_ringBlockMassSmallStatisticsGap_of_subseqLimits m k hK _ hRatioPos ?_ hε hSmall,
    tendsto_ringBlockMassSmallStatisticsGap_of_subseqLimits m k hK _ hRatioPos ?_ hε hSmall⟩
  · intro ψ hψ
    obtain ⟨φ, hφ, R, hR, hAC, _⟩ := hRight ψ hψ
    exact ⟨φ, hφ, R, hR, hAC⟩
  · intro ψ hψ
    obtain ⟨φ, hφ, R, hR, hAC, _⟩ := hLeft ψ hψ
    exact ⟨φ, hφ, R, hR, hAC⟩

end NHBandPoisson

