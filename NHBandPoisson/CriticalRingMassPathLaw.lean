module

public import NHBandPoisson.CriticalRingMassReadout
public import NHBandPoisson.WeakConvergenceVaryingReadout
public import NHBandPoisson.PinnedRingGibbsCriticalBridge
public import NHBandPoisson.RingEigenlineBoundedWidthWeakLimits

/-! The normalized block-mass profiles have the exponential path
limits predicted by the logarithmic profiles at bounded width ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def ringScaledBlockMassReadout (ℓ : ℕ) (W : ℝ) : RingIncrements ℓ → C(unitInterval, ℝ) :=
  ringScaledBlockMassPath ℓ (Real.sqrt ((ℓ : ℝ) / W)) ∘
    ringIncrementPathReadout ℓ (Real.sqrt (W / (ℓ : ℝ)))

theorem continuous_ringScaledBlockMassReadout {ℓ : ℕ} (hℓ : 0 < ℓ) (W : ℝ) :
    Continuous (ringScaledBlockMassReadout ℓ W) :=
  (continuous_ringScaledBlockMassPath hℓ _).comp (continuous_ringIncrementPathReadout _ _)

theorem ringScaledBlockMassReadout_at_site (k : ℕ) {W : ℝ} (hW : 0 < W)
    (y : RingIncrements (k + 1)) (j : Fin (k + 1)) :
    ringScaledBlockMassReadout (k + 1) W y (quadraticRingSiteTime j) =
      ((k + 1 : ℕ) : ℝ) * normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j := by
  have hℓ : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have he : Real.sqrt (((k + 1 : ℕ) : ℝ) / W) = (Real.sqrt (W / ((k + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [Real.sqrt_div hℓ.le, Real.sqrt_div hW.le, inv_div]
  unfold ringScaledBlockMassReadout
  rw [Function.comp_apply, he]
  exact ringScaledBlockMassPath_at_site k (Real.sqrt_pos.mpr (div_pos hW hℓ)) y j

theorem tendsto_ringScaledBlockMassReadout_of_logMassPathLaw
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (hLen : Tendsto ℓ atTop atTop)
    (W : ℕ → ℝ) {ratio : ℝ} (hRatio : Tendsto (fun n ↦ (ℓ n : ℝ) / W n) atTop (𝓝 ratio))
    {P : ∀ n, ProbabilityMeasure (RingIncrements (ℓ n))} {Q : ProbabilityMeasure C(unitInterval, ℝ)}
    (hP : Tendsto (fun n ↦ (P n).map (ringIncrementPathReadout (ℓ n) (Real.sqrt (W n / (ℓ n : ℝ)))))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ (P n).map (ringScaledBlockMassReadout (ℓ n) (W n))) atTop
      (𝓝 (Q.map (unitIntervalNormalizedExponentialPath (Real.sqrt ratio)))) := by
  let S (n : ℕ) := ringIncrementPathReadout (ℓ n) (Real.sqrt (W n / (ℓ n : ℝ)))
  let a (n : ℕ) := Real.sqrt ((ℓ n : ℝ) / W n)
  let F (n : ℕ) := ringScaledBlockMassPath (ℓ n) (a n)
  let G := unitIntervalNormalizedExponentialPath (Real.sqrt ratio)
  have hA : Tendsto a atTop (𝓝 (Real.sqrt ratio)) := (Real.continuous_sqrt.tendsto ratio).comp hRatio
  have hF (n : ℕ) : Measurable (F n) := (continuous_ringScaledBlockMassPath (hℓ n) _).measurable
  have hS (n : ℕ) : Measurable (S n) := (continuous_ringIncrementPathReadout _ _).measurable
  have hQ := tendsto_probabilityMeasure_map_of_varying_readout hP F hF G
    (continuous_unitIntervalNormalizedExponentialPath _) (fun ψ hψ _ _ hx ↦
      tendsto_ringScaledBlockMassPath_of_tendsto (ℓ ∘ ψ) (fun n ↦ hℓ (ψ n)) (hLen.comp hψ) (hA.comp hψ) hx)
  refine hQ.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  simp only [ProbabilityMeasure.toMeasure_map]
  change ((P n : Measure (RingIncrements (ℓ n))).map (S n)).map (F n) =
    (P n : Measure (RingIncrements (ℓ n))).map (F n ∘ S n)
  exact Measure.map_map (hF n) (hS n)

theorem tendsto_pinnedRingGibbsScaledBlockMassPathLaw_of_boundedWidth_smallPrefactor
    (q : ℕ → ℝ) {q₀ δ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWidth : Tendsto W atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n x y, H n x - H n y ≤ L n * ∑ i, |x.val i - y.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {ratio : ℝ} (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 ratio))
    (hSlope : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map
      (ringScaledBlockMassReadout (k n + 1) (W n))) atTop
      (𝓝 ((quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀').map
        (unitIntervalNormalizedExponentialPath (Real.sqrt ratio)))) := by
  have hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ ratio + 1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right ratio zero_lt_one))).mono fun _ hn ↦ hn.le
  exact tendsto_ringScaledBlockMassReadout_of_logMassPathLaw (fun n ↦ k n + 1) (fun _ ↦ Nat.succ_pos _)
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK) W hRatio
    (tendsto_pinnedRingGibbsInterpolatedPathLaw_of_boundedWidth_smallPrefactor q hq₀ hq₀' hδ hδ'
      hq hBulk hQL k hk hK W L hW hWidth hL H hH hLip hFin hScale hSlope)

set_option maxHeartbeats 3600000 in
theorem exists_comparison_rightEigenlineScaledBlockMassPath_subsequences
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioNonneg : 0 ≤ ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringScaledBlockMassReadout (k n + 1) ((m n + 2 : ℕ) : ℝ))
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath (Real.sqrt ratio))
    ∃ C > (0 : ℝ), ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ R : ProbabilityMeasure C(unitInterval, ℝ),
        Tendsto (P ∘ ψ ∘ φ) atTop (𝓝 R) ∧
        (R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ)) ∧
        (Q : Measure C(unitInterval, ℝ)) ≪ (R : Measure C(unitInterval, ℝ)) ∧
        ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
          (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real U) ∧
          (Q : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((R : Measure C(unitInterval, ℝ)).real U) := by
  let Z := C(unitInterval, ℝ)
  let W (n : ℕ) := ((m n + 2 : ℕ) : ℝ)
  let ℓ (n : ℕ) := k n + 1
  let G := unitIntervalNormalizedExponentialPath (Real.sqrt ratio)
  let Q := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
  let M (n : ℕ) := rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)
  let S (n : ℕ) := (M n).map (ringIncrementPathReadout (ℓ n) (Real.sqrt (W n / (ℓ n : ℝ))))
  have hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ ratio + 1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right ratio zero_lt_one))).mono fun _ hx ↦ hx.le
  have hA : 0 ≤ ratio + 1 := by positivity
  have hST := isTightMeasureSet_rightEigenlineInterpolatedLogMassPathLaw_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  have hSet : {((μ : ProbabilityMeasure Z) : Measure Z) | μ ∈ range S} =
      range (fun n ↦ (S n : Measure Z)) := by
    ext U
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact mem_range_self n
    · rintro ⟨n, rfl⟩
      exact ⟨S n, mem_range_self n, rfl⟩
  have hCompact := isCompact_closure_of_isTightMeasureSet (S := range S) (hSet.symm ▸ hST)
  obtain ⟨C, hC, hComp⟩ := exists_comparison_rightEigenlineInterpolatedLogMassPathWeakLimits_of_boundedWidthAndEnergy
    m k z hk hK hz hWidth hA hB hScale hEnergy
  refine ⟨C, hC, fun ψ hψ ↦ ?_⟩
  obtain ⟨U, _, φ, hφ, hSU⟩ := hCompact.isSeqCompact (x := S ∘ ψ)
    (fun n ↦ subset_closure (mem_range_self (ψ n)))
  have hψφ := hψ.comp hφ
  obtain ⟨_, _, hEvent⟩ := hComp hψφ hSU
  have hMass := tendsto_ringScaledBlockMassReadout_of_logMassPathLaw
    (ℓ ∘ ψ ∘ φ) (fun _ ↦ Nat.succ_pos _) ((tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK).comp hψφ.tendsto_atTop)
    (W ∘ ψ ∘ φ) (hRatio.comp hψφ.tendsto_atTop) (P := fun n ↦ M (ψ (φ n))) hSU
  have hBoth (A : Set Z) (hA : MeasurableSet A) :
      (U.map G : Measure Z).real A ≤ C * Real.sqrt ((Q.map G : Measure Z).real A) ∧
      (Q.map G : Measure Z).real A ≤ C * Real.sqrt ((U.map G : Measure Z).real A) := by
    have hG : Measurable G := (continuous_unitIntervalNormalizedExponentialPath _).measurable
    simp only [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hG hA]
    exact hEvent _ (hG hA)
  exact ⟨φ, hφ, U.map G, hMass,
    absolutelyContinuous_of_measureReal_le_sqrt (fun A hA ↦ (hBoth A hA).1),
    absolutelyContinuous_of_measureReal_le_sqrt (fun A hA ↦ (hBoth A hA).2), hBoth⟩

theorem exists_comparison_leftEigenlineScaledBlockMassPath_subsequences
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioNonneg : 0 ≤ ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 ratio))
    (hEnergy : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2 ≤ B) :
    let P (n : ℕ) := (leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringScaledBlockMassReadout (k n + 1) ((m n + 2 : ℕ) : ℝ))
    let Q := (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath (Real.sqrt ratio))
    ∃ C > (0 : ℝ), ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ R : ProbabilityMeasure C(unitInterval, ℝ),
        Tendsto (P ∘ ψ ∘ φ) atTop (𝓝 R) ∧
        (R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ)) ∧
        (Q : Measure C(unitInterval, ℝ)) ≪ (R : Measure C(unitInterval, ℝ)) ∧
        ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
          (R : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real U) ∧
          (Q : Measure C(unitInterval, ℝ)).real U ≤ C * Real.sqrt ((R : Measure C(unitInterval, ℝ)).real U) := by
  have hNorm (n : ℕ) : ‖Complex.conjCLE (z n)‖ = ‖z n‖ := Complex.norm_conj _
  simpa only [leftEigenlineIncrementLaw_eq_right_conj] using
    exists_comparison_rightEigenlineScaledBlockMassPath_subsequences
      m k (fun n ↦ Complex.conjCLE (z n)) hk hK (fun n ↦ by rw [hNorm]; exact hz n)
      hWidth hRatioNonneg hB hRatio (by simpa only [hNorm] using hEnergy)

end NHBandPoisson
