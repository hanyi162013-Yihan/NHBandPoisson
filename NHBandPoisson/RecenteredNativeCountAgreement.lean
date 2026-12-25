module

public import NHBandPoisson.NaturallyUnfoldedBorelCountVariation
public import NHBandPoisson.SeparatedOneCutBorelCountFamilies
public import NHBandPoisson.MarkedPoissonSinglePairCount

/-! Changing the unfolding scale to use the local limiting density
does not change any fixed bounded Borel count with high probability. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

theorem measureReal_scaledBandWindowCount_ne_le_symmDiff_mean
    {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B D : Set ℂ} (hB : MeasurableSet B) (hD : MeasurableSet D) :
    μ.real {A | scaledBandWindowCount s z B A ≠ scaledBandWindowCount s z D A} ≤
      ∫ A, (scaledBandWindowCount s z (B ∆ D) A : ℝ) ∂μ := by
  have hSub : {A : BandMatrix W L | scaledBandWindowCount s z B A ≠ scaledBandWindowCount s z D A} ⊆
      {A | scaledBandWindowCount s z (B ∆ D) A ≠ 0} := by
    intro A hA h0
    let w (j : Fin (Fintype.card (Site W L))) := (s : ℂ) * (orderedEigenvalues A j - z)
    let ν := (PlanarVagueMeasure.ofFinite w).measure
    have hNull : ν (B ∆ D) = 0 := by
      rw [show ν (B ∆ D) = (scaledBandWindowCount s z (B ∆ D) A : ℝ≥0∞) from
        measure_ofFinite_eq_windowCount w (hB.symmDiff hD), h0, Nat.cast_zero]
    have hEq := measure_congr (measure_symmDiff_eq_zero_iff.mp hNull)
    change (PlanarVagueMeasure.ofFinite w).measure B = (PlanarVagueMeasure.ofFinite w).measure D at hEq
    rw [measure_ofFinite_eq_windowCount w hB, measure_ofFinite_eq_windowCount w hD] at hEq
    exact hA (by exact_mod_cast hEq)
  exact (measureReal_mono hSub).trans (measureReal_nonzero_count_le_integral μ
    (measurable_scaledBandWindowCount s z (hB.symmDiff hD))
    (integrable_scaledBandWindowCount_real μ s z (hB.symmDiff hD)))

set_option maxHeartbeats 7800000 in
theorem tendsto_cutPairRecenteredNativeCountDisagreement_zero
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (a : ℕ → ℂ) (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hA : ∀ n, ‖a n‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (b : Bool) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n := z n + a n / (s n : ℂ)
    let t n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n))
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
      scaledBandWindowCount (s n) (v n) B (cutPairView A b) ≠
        scaledBandWindowCount (t n) (v n) B (cutPairView A b)}) atTop (𝓝 0) := by
  intro s v t
  obtain ⟨c, hc, hDensity⟩ := hLower δ hδ hδ'
  let N n := ((W n * L n : ℕ) : ℝ)
  have hPos n : 0 < N n := by
    change 0 < ((W n * L n : ℕ) : ℝ)
    exact_mod_cast Nat.mul_pos (by have := hW n; omega) (by have := hL n; omega)
  have hν n := hDensity (W n) (hW n) (z n) (hz n)
  have hs n : 0 < s n := Real.sqrt_pos_of_pos (mul_pos (hPos n) (hc.trans_le (hν n)))
  have hsN n : c * N n ≤ (s n) ^ 2 := by
    change c * N n ≤ (Real.sqrt (N n * bulkMeanDensityLimit (W n) (z n))) ^ 2
    rw [Real.sq_sqrt (mul_nonneg (hPos n).le (hc.le.trans (hν n))), mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν n) (hPos n).le
  have hS : Tendsto s atTop atTop := by
    have hN' : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    apply tendsto_atTop_mono _ (Real.tendsto_sqrt_atTop.comp (hN'.const_mul_atTop hc))
    intro n
    simpa only [Function.comp_apply, Real.sqrt_sq (hs n).le] using Real.sqrt_le_sqrt (hsN n)
  have hWide n : 1 ≤ 2 * R n + 1 := by linarith [hR n]
  have hOffset n : ‖a n‖ ≤ 2 * R n + 1 := by linarith [hR n, hA n]
  have hV : ∀ᶠ n in atTop, v n ∈ bulk (δ / 2) := by
    filter_upwards [eventually_growingWindow_bulkDensityRatio hLower hδ hδ' W L hW hL hN
      (fun n ↦ 2 * R n + 1) hWide hGrowth zero_lt_one] with n hn
    exact (hn (z n) (hz n) (a n) (by simpa only [mem_closedBall, dist_zero_right] using hOffset n)).1
  let r n := Real.sqrt (bulkMeanDensityLimit (W n) (v n) / bulkMeanDensityLimit (W n) (z n))
  have hFactor : Tendsto r atTop (𝓝 1) ∧ ∀ n, r n * s n = t n :=
    tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN (fun n ↦ 2 * R n + 1)
      hWide hGrowth z a hz hOffset
  let D n := (fun w : ℂ ↦ r n • w) ⁻¹' B
  have hD n : MeasurableSet (D n) := ((continuous_const (y := r n)).smul (continuous_id (X := ℂ))).measurable hB
  have hVol : Tendsto (fun n ↦ volume.real (D n ∆ B)) atTop (𝓝 0) :=
    tendsto_volumeReal_smul_preimage_symmDiff hFactor.1 hB hBb
  obtain ⟨K, hK, hSubset⟩ := hBb.subset_ball_lt 0 (0 : ℂ)
  have hBK : B ⊆ closedBall (0 : ℂ) K := hSubset.trans ball_subset_closedBall
  obtain ⟨M, _, hMean⟩ := exists_cutPair_scaledWindowMean_upper (δ := δ / 2) (by positivity) (by linarith)
    hc W L s hs hsN hS hW hL hN (singleCutBandwidthScale_of_poisson hN hScale) (R := 2 * K) (by positivity)
  have hBound : ∀ᶠ n in atTop, D n ∆ B ⊆ closedBall (0 : ℂ) (2 * K) := by
    filter_upwards [hFactor.1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    exact symmDiff_subset_union.trans (union_subset
      (smul_preimage_subset_closedBall (mem_Ioi.mp hn).le hBK)
      (hBK.trans (closedBall_subset_closedBall (by linarith))))
  have hEstimate (n : ℕ) (hDMean : ∀ z ∈ bulk (δ / 2), ∀ U : Set ℂ, MeasurableSet U →
      U ⊆ closedBall (0 : ℂ) (2 * K) →
      (∫ A, (scaledBandWindowCount (s n) z U A : ℝ) ∂matrixLaw (W n) (L n)) ≤ M * volume.real U ∧
      (∫ A, (scaledBandWindowCount (s n) z U A : ℝ) ∂openMatrixLaw (W n) (L n)) ≤ M * volume.real U)
      (hv : v n ∈ bulk (δ / 2)) (hBd : D n ∆ B ⊆ closedBall (0 : ℂ) (2 * K)) :
      (matrixLaw (W n) (L n)).real {A |
        scaledBandWindowCount (s n) (v n) B (cutPairView A b) ≠
          scaledBandWindowCount (t n) (v n) B (cutPairView A b)} ≤ M * volume.real (D n ∆ B) := by
    have hEq (A : BandMatrix (W n) (L n)) :
        scaledBandWindowCount (t n) (v n) B A = scaledBandWindowCount (s n) (v n) (D n) A :=
      (hFactor.2 n) ▸ scaledBandWindowCount_mul_scale (r n) (s n) (v n) B A
    let Bad := {A : BandMatrix (W n) (L n) |
      scaledBandWindowCount (s n) (v n) (D n) A ≠ scaledBandWindowCount (s n) (v n) B A}
    have hBad : MeasurableSet Bad :=
      (measurableSet_eq_fun (measurable_scaledBandWindowCount _ _ (hD n)) (measurable_scaledBandWindowCount _ _ hB)).compl
    have hTest :
        {A | scaledBandWindowCount (s n) (v n) B (cutPairView A b) ≠
          scaledBandWindowCount (t n) (v n) B (cutPairView A b)} = (fun A ↦ cutPairView A b) ⁻¹' Bad := by
      ext A
      simp only [hEq, mem_ofPred_eq, Set.mem_preimage, Bad, ne_comm]
    have hMeanN := hDMean (v n) hv (D n ∆ B) ((hD n).symmDiff hB) hBd
    rw [hTest, ← map_measureReal_apply (measurable_cutPairView _ _ b) hBad]
    cases b
    · change ((matrixLaw (W n) (L n)).map id).real Bad ≤ _
      rw [Measure.map_id]
      exact (measureReal_scaledBandWindowCount_ne_le_symmDiff_mean _ _ _ (hD n) hB).trans hMeanN.1
    · change ((matrixLaw (W n) (L n)).map cutPeriodicWrap).real Bad ≤ _
      rw [(measurePreserving_cutPeriodicWrap (W n) (L n)).map_eq]
      exact (measureReal_scaledBandWindowCount_ne_le_symmDiff_mean _ _ _ (hD n) hB).trans hMeanN.2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa using hVol.const_mul M)
  filter_upwards [hMean, hV, hBound] with n hn hv hb
  exact hEstimate n hn hv hb

end NHBandPoisson
