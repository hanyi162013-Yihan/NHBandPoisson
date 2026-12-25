module

public import NHBandPoisson.BorelWindowTranslationArea
public import NHBandPoisson.ClusteredRingOpenPoissonCoupling
public import NHBandPoisson.RecenteredNativeCountAgreement

/-! Changing the microscopic center by a vanishing offset changes a
prescribed bounded Borel count with probability tending to zero. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 11500000 in
theorem tendsto_cutPairRecenteredMovingCountDisagreement_zero
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (a : ℕ → ℂ) (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hA : ∀ n, ‖a n‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 0))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (view : Bool) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n := z n + a n / (s n : ℂ)
    let w n := v n + d n / (s n : ℂ)
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
      scaledBandWindowCount (s n) (v n) B (cutPairView A view) ≠
        scaledBandWindowCount (s n) (w n) B (cutPairView A view)}) atTop (𝓝 0) := by
  intro s v w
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
  let D n := translatedWindow (d n) B
  have hD n : MeasurableSet (D n) := measurableSet_translatedWindow _ hB
  have hVol : Tendsto (fun n ↦ volume.real (D n ∆ B)) atTop (𝓝 0) := by
    have hZero : translatedWindow 0 B = B := by rw [translatedWindow_eq_preimage]; simp
    simpa only [D, hZero] using tendsto_volumeReal_translatedWindow_symmDiff hd hB hBb
  obtain ⟨K, hK, hSubset⟩ := hBb.subset_ball_lt 0 (0 : ℂ)
  have hBK : B ⊆ closedBall (0 : ℂ) K := hSubset.trans ball_subset_closedBall
  obtain ⟨M, _, hMean⟩ := exists_cutPair_scaledWindowMean_upper (δ := δ / 2) (by positivity) (by linarith)
    hc W L s hs hsN hS hW hL hN (singleCutBandwidthScale_of_poisson hN hScale) (R := K + 1) (by positivity)
  have hBound : ∀ᶠ n in atTop, D n ∆ B ⊆ closedBall (0 : ℂ) (K + 1) := by
    filter_upwards [(Metric.tendsto_nhds.mp hd) 1 zero_lt_one] with n hn
    rw [dist_zero_right] at hn
    exact symmDiff_subset_union.trans (union_subset
      (translatedWindow_subset_closedBall hBK (by linarith))
      (hBK.trans (closedBall_subset_closedBall (by linarith))))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hVol.const_mul M)
  filter_upwards [hMean, hV, hBound] with n hMeanN hv hBoundN
  let Bad := {A : BandMatrix (W n) (L n) |
    scaledBandWindowCount (s n) (v n) B A ≠ scaledBandWindowCount (s n) (v n) (D n) A}
  have hBad : MeasurableSet Bad := (measurableSet_eq_fun
    (measurable_scaledBandWindowCount _ _ hB) (measurable_scaledBandWindowCount _ _ (hD n))).compl
  have hEq :
      {A | scaledBandWindowCount (s n) (v n) B (cutPairView A view) ≠
        scaledBandWindowCount (s n) (w n) B (cutPairView A view)} =
      (fun A ↦ cutPairView A view) ⁻¹' Bad := by
    ext A
    simp only [Bad, w, D, mem_setOf_eq, mem_preimage, scaledBandWindowCount_recenter _ (hs n).ne']
  rw [hEq, ← map_measureReal_apply (measurable_cutPairView _ _ view) hBad]
  have hDMean := hMeanN (v n) hv (D n ∆ B) ((hD n).symmDiff hB) hBoundN
  cases view
  · change ((matrixLaw (W n) (L n)).map id).real Bad ≤ _
    rw [Measure.map_id]
    have h := measureReal_scaledBandWindowCount_ne_le_symmDiff_mean
      (matrixLaw (W n) (L n)) (s n) (v n) hB (hD n)
    rw [symmDiff_comm B (D n)] at h
    exact h.trans hDMean.1
  · change ((matrixLaw (W n) (L n)).map cutPeriodicWrap).real Bad ≤ _
    rw [(measurePreserving_cutPeriodicWrap (W n) (L n)).map_eq]
    have h := measureReal_scaledBandWindowCount_ne_le_symmDiff_mean
      (openMatrixLaw (W n) (L n)) (s n) (v n) hB (hD n)
    rw [symmDiff_comm B (D n)] at h
    exact h.trans hDMean.2

end NHBandPoisson
