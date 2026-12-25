module

public import NHBandPoisson.MarkedPoissonPairWindowCounts
public import NHBandPoisson.PlanarBorelWindowApproximation

/-! Borel spectral-location sets of finite intensity can be
approximated by finite unions of compact continuity rectangles. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal symmDiff

namespace NHBandPoisson

theorem uniformBlockLocationLaw_frontier_closedBall_null (t r : ℝ) :
    uniformBlockLocationLaw (frontier (closedBall t r)) = 0 := by
  apply measure_mono_null frontier_closedBall_subset_sphere
  rw [uniformBlockLocationLaw, Measure.restrict_apply (isClosed_sphere.measurableSet)]
  exact measure_mono_null inter_subset_left (Measure.addHaar_sphere volume t r)

theorem markedPairIntensity_frontier_closedRectangle_null (w : ℂ) (t r : ℝ) :
    markedPairIntensity (frontier (closedBall w r ×ˢ closedBall t r)) = 0 := by
  rw [frontier_prod_eq]
  apply measure_union_null
  · rw [markedPairIntensity, Measure.prod_prod, uniformBlockLocationLaw_frontier_closedBall_null, mul_zero]
  · have hZero : (volume : Measure ℂ) (frontier (closedBall w r)) = 0 :=
      measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume w r)
    rw [markedPairIntensity, Measure.prod_prod, hZero, zero_mul]

theorem exists_compact_markedPairContinuity_between {K U : Set (ℂ × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C, IsCompact C ∧ markedPairIntensity (frontier C) = 0 ∧
      (∀ w, uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' C)) = 0) ∧ K ⊆ C ∧ C ⊆ U := by
  classical
  have hR (x : K) : ∃ r > 0, closedBall (x.val.1) r ×ˢ closedBall (x.val.2) r ⊆ U := by
    obtain ⟨r, hr, hSub⟩ := Metric.isOpen_iff.mp hU x (hKU x.property)
    refine ⟨r / 2, by positivity, ?_⟩
    rw [closedBall_prod_same]
    exact (closedBall_subset_ball (by linarith : r / 2 < r)).trans hSub
  choose r hr hSub using hR
  have hCover : K ⊆ ⋃ x : K, ball x.val (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (r x))
    (fun _ ↦ isOpen_ball) hCover
  let A (x : K) := closedBall (x.val.1) (r x) ×ˢ closedBall (x.val.2) (r x)
  let C := ⋃ x ∈ s, A x
  have hC : IsCompact C := s.isCompact_biUnion fun _ _ ↦ (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hNull : markedPairIntensity (frontier C) = 0 := by
    apply measure_mono_null (s.frontier_biUnion_subset A)
    exact (measure_biUnion_null_iff s.finite_toSet.countable).mpr
      fun x _ ↦ markedPairIntensity_frontier_closedRectangle_null x.val.1 x.val.2 (r x)
  have hSection (w : ℂ) : uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' C)) = 0 := by
    rw [show Prod.mk w ⁻¹' C = ⋃ x ∈ s, Prod.mk w ⁻¹' A x by ext t; simp [C]]
    apply measure_mono_null (s.frontier_biUnion_subset (fun x ↦ Prod.mk w ⁻¹' A x))
    refine (measure_biUnion_null_iff s.finite_toSet.countable).mpr fun x _ ↦ ?_
    by_cases hw : w ∈ closedBall x.val.1 (r x)
    · rw [show Prod.mk w ⁻¹' A x = closedBall x.val.2 (r x) by ext t; simp [A, hw]]
      exact uniformBlockLocationLaw_frontier_closedBall_null _ _
    · rw [show Prod.mk w ⁻¹' A x = ∅ by ext t; simp [A, hw], frontier_empty, measure_empty]
  refine ⟨C, hC, hNull, hSection, hs.trans (iUnion₂_mono fun x _ ↦ ?_), iUnion₂_subset fun x _ ↦ hSub x⟩
  change ball x.val (r x) ⊆ A x
  change ball x.val (r x) ⊆ closedBall x.val.1 (r x) ×ˢ closedBall x.val.2 (r x)
  rw [closedBall_prod_same]
  exact ball_subset_closedBall

instance isLocallyFiniteMeasure_markedPairIntensity : IsLocallyFiniteMeasure markedPairIntensity := by
  constructor
  intro x
  refine ⟨closedBall x.1 1 ×ˢ (univ : Set ℝ), prod_mem_nhds (closedBall_mem_nhds _ zero_lt_one) Filter.univ_mem, ?_⟩
  rw [markedPairIntensity, Measure.prod_prod, measure_univ, mul_one]
  exact (isCompact_closedBall _ _).measure_lt_top

theorem exists_compact_markedPairContinuity_symmDiff_lt {D U : Set (ℂ × ℝ)}
    (hD : MeasurableSet D) (hFinite : markedPairIntensity D ≠ ∞) (hU : IsOpen U) (hDU : D ⊆ U)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C, IsCompact C ∧ markedPairIntensity (frontier C) = 0 ∧
      (∀ w, uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' C)) = 0) ∧
      C ⊆ U ∧ markedPairIntensity (D ∆ C) < ε := by
  have hHalf : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε, by norm_num⟩
  obtain ⟨K, hKD, hK, hDK⟩ := hD.exists_isCompact_sdiff_lt hFinite hHalf
  obtain ⟨V, hKV, hV, hVol⟩ := hK.exists_isOpen_lt_add (μ := markedPairIntensity) hHalf
  obtain ⟨C, hC, hNull, hSections, hKC, hCV⟩ := exists_compact_markedPairContinuity_between hK (hV.inter hU)
    (subset_inter hKV (hKD.trans hDU))
  have hVK : markedPairIntensity (V.diff K) < ε / 2 :=
    measure_sdiff_lt_of_lt_add hK.measurableSet.nullMeasurableSet hKV hK.measure_lt_top.ne hVol
  refine ⟨C, hC, hNull, hSections, hCV.trans inter_subset_right, ?_⟩
  rw [measure_symmDiff_eq hD.nullMeasurableSet hC.measurableSet.nullMeasurableSet, ← ENNReal.add_halves ε]
  exact ENNReal.add_lt_add
    ((measure_mono (sdiff_subset_sdiff Subset.rfl hKC)).trans_lt hDK)
    ((measure_mono (sdiff_subset_sdiff (hCV.trans inter_subset_left) hKD)).trans_lt hVK)

end NHBandPoisson
