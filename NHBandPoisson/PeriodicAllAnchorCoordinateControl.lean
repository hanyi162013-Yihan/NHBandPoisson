module

public import NHBandPoisson.PeriodicAllAnchorReadout

/-! Under the full finite-ring anchor law, each fixed radial rank
is close to its barycenter and its centered profile is close to zero. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_real_fullSampledRankAnchor_far
    (hLoc : BulkPeriodicEigenvectorMaximizersAgree) (hWeak : BulkPeriodicNearestMarkedLaw)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (q : ℕ)
    (r : ∀ n, Fin (Fintype.card (Site (W n) (L n)))) (hr : ∀ᶠ n in atTop, (r n).val = q)
    (left : Bool) {d : ℝ} (hd : 0 < d) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ (fullOrientedLineAnchorLaw (W n) (L n)).real {p |
      d < |(fullSampledRankObservation left (s n) (z n) (r n) p).1.2 -
        (periodicNearestMarkedPoint false left (s n) (z n) p.1 (r n).val).2|}) atTop (𝓝 0) := by
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let A n := periodicRadialFamilyBarycenters (fun _ : Fin 1 ↦ left) (s n) (z n) (fun _ ↦ r n)
  have hA n : Measurable (A n) := measurable_periodicRadialFamilyBarycenters _ _ _ _
  have hT := tendsto_periodicRadialFamilyBarycenterLaw hWeak δ hδ hδ' W L hW hL hN hScale z hz
    (fun _ : Fin 1 ↦ q) (fun n _ ↦ r n) (hr.mono fun _ h _ ↦ h) (fun _ ↦ left)
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_real_radialFamilyOutside_lt _ _ hT (half_pos hε)
  let E n := {A : BandMatrix (W n) (L n) |
    ¬ periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s n : ℂ) * (w - z n)) ⁻¹' ball 0 R) d A}
  have hE := hLoc δ hδ hδ' W L hW hL hN hScale z hz (ball (0 : ℂ) R) measurableSet_ball isBounded_ball d hd
  filter_upwards [hR, (tendsto_order.mp hE).2 (ε / 2) (half_pos hε)] with n hn hBad
  let B : Set (FullAnchorInput (W n) (L n)) := (A n ∘ Prod.fst) ⁻¹' radialFamilyOutside (k := 1) R
  let D : Set (FullAnchorInput (W n) (L n)) := Prod.fst ⁻¹' E n
  have hB : (μ n).real B < ε / 2 := by
    change ((matrixLaw (W n) (L n)).map (A n)).real (radialFamilyOutside (k := 1) R) < ε / 2 at hn
    change (μ n).real ((A n ∘ Prod.fst) ⁻¹' radialFamilyOutside (k := 1) R) < ε / 2
    rw [← map_measureReal_apply ((hA n).comp measurable_fst) (isClosed_radialFamilyOutside R).measurableSet,
      ← Measure.map_map (hA n) measurable_fst, map_fst_fullOrientedLineAnchorLaw]
    exact hn
  have hD : (μ n).real D < ε / 2 := by
    have hMap := Measure.le_map_apply (μ := μ n) measurable_fst.aemeasurable (E n)
    rw [map_fst_fullOrientedLineAnchorLaw] at hMap
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hMap).trans_lt hBad
  let Far : Set (FullAnchorInput (W n) (L n)) := {p | d <
    |(fullSampledRankObservation left (s n) (z n) (r n) p).1.2 -
      (periodicNearestMarkedPoint false left (s n) (z n) p.1 (r n).val).2|}
  have hActual := ae_familyLineAnchorLaw_actualEigenlines (hW n)
    (fun i : OrientedLineLabels (W n) (L n) ↦ i.1) (select := fun i _ ↦ i.2) (fun _ ↦ measurable_const)
  have hSubset : ∀ᵐ p ∂μ n, p ∈ Far → p ∈ B ∪ D := by
    filter_upwards [hActual] with p hp hFar
    by_contra hn
    have hGood : periodicEigenvectorMaximizersAgree
        ((fun w : ℂ ↦ (s n : ℂ) * (w - z n)) ⁻¹' ball 0 R) d p.1 :=
      not_not.mp (fun hh ↦ hn (Or.inr hh))
    have hNear : (periodicNearestMarkedPoint false left (s n) (z n) p.1 (r n).val).1 ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]
      exact lt_of_not_ge (fun hh ↦ hn (Or.inl ⟨0, hh⟩))
    let i := (left, periodicRadialRankLineIndex left (s n) (z n) (r n) p.1)
    obtain ⟨v, hv, hPair, hP, hMax⟩ := hp i
    exact (not_lt_of_ge (abs_sampledBlockCoordinate_sub_nearestBarycenter_le left (s n) (z n) (r n) (p.2 i)
      hGood hNear hv hPair hP hMax)) hFar
  calc
    _ ≤ (μ n).real (B ∪ D) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSubset)
    _ ≤ (μ n).real B + (μ n).real D := measureReal_union_le _ _
    _ < _ := by linarith only [hB, hD]

theorem tendsto_real_fullSampledRankProfile_far
    (hCircle : BulkPeriodicRadialRankCenteredCircleProfileLimit)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (q : ℕ)
    (r : ∀ n, Fin (Fintype.card (Site (W n) (L n)))) (hr : ∀ᶠ n in atTop, (r n).val = q)
    (left : Bool) {d : ℝ} (hd : 0 < d) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ (fullOrientedLineAnchorLaw (W n) (L n)).real {p |
      d < dist (fullSampledRankObservation left (s n) (z n) (r n) p).2 circleZeroProfileMark}) atTop (𝓝 0) := by
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let A n := (Prod.fst ∘ centerAtRingAnchor) ∘ readFullRankAnchor left (s n) (z n) (r n)
  let E n := {A | d < dist (periodicSelectedCircleProfileMark left
    (periodicRadialRankLineIndex left (s n) (z n) (r n)) A) circleZeroProfileMark}
  have hA n : Measurable (A n) := (measurable_fst.comp measurable_centerAtRingAnchor).comp
    (measurable_readFullRankAnchor left (s n) (z n) (r n))
  have hE n : MeasurableSet (E n) := measurableSet_lt measurable_const
    ((measurable_periodicSelectedCircleProfileMark left
      (measurable_periodicRadialRankLineIndex left (s n) (z n) (r n))).dist measurable_const)
  have he n : (μ n).real (A n ⁻¹' E n) = (periodicRadialRankCenteredLaw left (s n) (z n) (r n)).real (E n) := by
    rw [← map_measureReal_apply (hA n) (hE n), map_fullOrientedLineAnchorLaw_readCenteredRankMatrix]
  change Tendsto (fun n ↦ (μ n).real (A n ⁻¹' E n)) atTop (𝓝 0)
  simp_rw [he]
  exact hCircle δ hδ hδ' W L hW hL hN hScale z hz q r hr left d hd

end NHBandPoisson
