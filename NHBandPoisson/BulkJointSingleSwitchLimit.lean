module

public import NHBandPoisson.BulkNearestPairBisectorLimit
public import NHBandPoisson.BulkSegmentSingleSwitchGeometry

/-! Conditional on both endpoint changes, each matrix spectrum
has a single switch with high probability and the locations agree in the limit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 15000000 in
theorem exists_bandJointSingleNearestSwitch
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    let μ n := matrixLaw (W n) (L n)
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      let E n := bandBothDistinctNearestPairEvent (W := W n) (L := L n) (s n) (z n) (r n)
      let F n := bandSegmentBadEvent (W := W n) (L := L n) (s n) (z n) (r n)
      (∀ᶠ n in atTop, 0 < (μ n).real (E n)) ∧
      Tendsto (fun n ↦ (μ n).real (E n)/r n) atTop (𝓝 (4/Real.pi)) ∧
      Tendsto (fun n ↦ (cond (μ n) (E n)).real (F n)ᶜ) atTop (𝓝 1) ∧
      (∀ n, ∀ᵐ A ∂cond (μ n) (E n), A ∉ F n → ∀ v : Bool, bandSingleNearestSwitch (s n) (z n) (r n) v A) ∧
      Tendsto (fun n ↦ (bandJointConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) (r n)).map
        (jointNearestPairGapBisectorFraction (r n))) atTop (𝓝 diagonalOpenUnitUniform) := by
  intro s μ
  let K := 160*Real.pi^2+1
  let V (r : ℝ) (n : ℕ) :=
    (μ n).real (bandSegmentBadEvent (s n) (z n) r) < K*r^2
  have hV (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) : ∀ᶠ n in atTop, V r n :=
    eventually_real_bandSegmentBadEvent_le hCoupling hδ hδ' W L hW hL hN hScale z hz hr hr₁
  obtain ⟨r, hr, hr₀, hPos, hRate, _, hLaw, hBound⟩ :=
    exists_bandJointNearestPairShrinkingGap_with hCoupling hδ hδ' W L hW hL hN hScale z hz V hV
  refine ⟨r, hr, hr₀, ?_⟩
  dsimp only
  let E n := bandBothDistinctNearestPairEvent (W := W n) (L := L n) (s n) (z n) (r n)
  let F n := bandSegmentBadEvent (W := W n) (L := L n) (s n) (z n) (r n)
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_bandDistinctNearestPairEvent _ _ _ false).inter
      (measurableSet_bandDistinctNearestPairEvent _ _ _ true)
  have hF (n : ℕ) : MeasurableSet (F n) := measurableSet_bandSegmentBadEvent _ _ _
  have hKR : Tendsto (fun n ↦ K*r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr₀.const_mul K
  have hFRate : Tendsto (fun n ↦ (μ n).real (F n)/r n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg measureReal_nonneg (hr n).le) _ hKR
    filter_upwards [hBound] with n hn
    have h := div_le_div_of_nonneg_right hn.le (hr n).le
    change (μ n).real (F n) / r n ≤ K*r n
    rwa [pow_two, ← mul_assoc, mul_div_cancel_right₀ _ (hr n).ne'] at h
  have hRatio : Tendsto (fun n ↦ (μ n).real (F n)/(μ n).real (E n)) atTop (𝓝 0) := by
    have h := hFRate.div hRate (show 4/Real.pi ≠ 0 by positivity)
    rw [zero_div] at h
    apply h.congr
    intro n
    exact div_div_div_cancel_right₀ (hr n).ne' _ _
  have hBad : Tendsto (fun n ↦ (cond (μ n) (E n)).real (F n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ hRatio
    intro n
    rw [measureReal_def, cond_apply (hE n) (μ n), ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def]
    change ((μ n).real (E n))⁻¹ * (μ n).real (E n ∩ F n) ≤ (μ n).real (F n)/(μ n).real (E n)
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (measureReal_mono inter_subset_right) measureReal_nonneg
  have hGood : Tendsto (fun n ↦ (cond (μ n) (E n)).real (F n)ᶜ) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hBad
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hPos] with n hn
    have hn' : 0 < (μ n).real (E n) := hn
    have hNonzero : μ n (E n) ≠ 0 := fun hz ↦ hn'.ne' (by simp [measureReal_def,hz])
    have : IsProbabilityMeasure (cond (μ n) (E n)) := cond_isProbabilityMeasure hNonzero
    rw [measureReal_compl (hF n), probReal_univ]
  refine ⟨hPos, hRate, hGood, ?_, tendsto_map_jointNearestPairGapBisectorFraction _ hr₀ hLaw⟩
  intro n
  have hAE : ∀ᵐ A ∂cond (μ n) (E n), A ∈ E n := by
    rw [ae_iff]
    have hEmpty : E n ∩ {a | a ∉ E n} = ∅ := by ext a; simp
    rw [cond_apply (hE n) (μ n), hEmpty, measure_empty, mul_zero]
  have hCard : 2 < Fintype.card (Site (W n) (L n)) := by
    rw [card_site]
    exact (show 2 < L n by have := hL n; omega).trans_le (Nat.le_mul_of_pos_left _ (by have := hW n; omega))
  filter_upwards [hAE] with A hA hF v
  have hAv : A ∈ bandDistinctNearestPairEvent (s n) (z n) (r n) v := by
    cases v
    · exact hA.1
    · exact hA.2
  exact bandSingleNearestSwitch_of_not_bad (hr n) hCard hAv hF

end NHBandPoisson
