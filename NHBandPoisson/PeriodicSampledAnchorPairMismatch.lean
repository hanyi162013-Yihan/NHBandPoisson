module

public import NHBandPoisson.PeriodicSampledAnchorCompactPairCount
public import NHBandPoisson.MarkedPairWindowApproximation

/-! The compact-window approximation and the mean bound control
disagreement of the complete marked count on a Borel window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Classical ENNReal Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem frontier_symmDiff_subset_frontiers {X : Type*} [TopologicalSpace X] (D C : Set X) :
    frontier (D ∆ C) ⊆ frontier D ∪ frontier C := by
  have h₁ : frontier (D ∩ Cᶜ) ⊆ frontier D ∪ frontier C := by
    refine (frontier_inter_subset D Cᶜ).trans ?_
    rw [frontier_compl]
    exact union_subset (inter_subset_left.trans subset_union_left) (inter_subset_right.trans subset_union_right)
  have h₂ : frontier (C ∩ Dᶜ) ⊆ frontier D ∪ frontier C := by
    refine (frontier_inter_subset C Dᶜ).trans ?_
    rw [frontier_compl]
    exact union_subset (inter_subset_left.trans subset_union_right) (inter_subset_right.trans subset_union_left)
  change frontier ((D ∩ Cᶜ) ∪ (C ∩ Dᶜ)) ⊆ _
  exact (frontier_union_subset _ _).trans
    (union_subset (inter_subset_left.trans h₁) (inter_subset_right.trans h₂))

set_option maxHeartbeats 1200000 in
theorem tendsto_real_sampledAnchorPairCountMismatch
    (hMean : BulkPeriodicSampledAnchorPairMean)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (P : Measure (FullAnchorCouplingSpace W L)) [IsProbabilityMeasure P]
    (hTarget : P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law)
    (hFull : ∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n))
    (b : Bool) (R : ℝ) (hR : 0 ≤ R) {D : Set (ℂ × ℝ)} (hD : MeasurableSet D)
    (hSub : D ⊆ closedBall (0 : ℂ) R ×ˢ univ)
    (hFront : ∀ᵐ w ∂(volume : Measure ℂ), uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' D)) = 0) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    (∀ᵐ p ∂P, Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n)) atTop
      (𝓝 (MarkedPoissonSample.sampledAnchorProfileConfiguration p.1.1))) →
    Tendsto (fun n ↦ P.real {p | periodicSampledAnchorPairCount b (s n) (z n) D (p.2 n) ≠
      MarkedPoissonSample.orientedPairCount b D p.1.1}) atTop (𝓝 0) := by
  intro s hVague
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  let A (B : Set (ℂ × ℝ)) n := periodicSampledAnchorPairCount (W := W n) (L := L n) b (s n) (z n) B
  let Q (B : Set (ℂ × ℝ)) := MarkedPoissonSample.orientedPairCount b B
  let M (B : Set (ℂ × ℝ)) n := {p | A B n (π n p) ≠ Q B (τ p)}
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hA {B : Set (ℂ × ℝ)} (hB : MeasurableSet B) n : Measurable (A B n) :=
    measurable_periodicSampledAnchorPairCount b (s n) (z n) hB
  have hQ {B : Set (ℂ × ℝ)} (hB : MeasurableSet B) : Measurable (Q B) :=
    MarkedPoissonSample.measurable_orientedPairCount b hB
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := closedBall (0 : ℂ) (R + 1)
  let V := ball (0 : ℂ) (R + 1) ×ˢ (univ : Set ℝ)
  have hDV : D ⊆ V := hSub.trans (Set.prod_mono (closedBall_subset_ball (lt_add_one R)) Subset.rfl)
  have hVK : V ⊆ K ×ˢ univ := Set.prod_mono ball_subset_closedBall Subset.rfl
  have hDfinite := markedPairIntensity_ne_top_of_spectralBound isBounded_closedBall hSub
  obtain ⟨C, hC, hCNull, hSections, hCV, hClose⟩ := exists_compact_markedPairContinuity_symmDiff_lt
    hD hDfinite (isOpen_ball.prod isOpen_univ) hDV (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 6)).ne'
  let U := D ∆ C
  have hU : MeasurableSet U := hD.symmDiff hC.measurableSet
  have hUK : U ⊆ K ×ˢ univ := symmDiff_subset_union.trans (union_subset (hDV.trans hVK) (hCV.trans hVK))
  have hUFront : ∀ᵐ w ∂(volume : Measure ℂ), uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' U)) = 0 := by
    filter_upwards [hFront] with w hw
    change uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' (D ∆ C))) = 0
    rw [preimage_symmDiff]
    exact measure_mono_null (frontier_symmDiff_subset_frontiers _ _) (measure_union_null hw (hSections w))
  have hSmall : markedPairIntensity.real U < ε / 6 := by
    have h := (ENNReal.toReal_lt_toReal (markedPairIntensity_ne_top_of_spectralBound isBounded_closedBall hUK)
      ENNReal.ofReal_ne_top).mpr hClose
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 6)] using h
  have hMid : Tendsto (fun n ↦ P.real (M C n)) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P
    · intro n
      exact (measurableSet_eq_fun ((hA hC.measurableSet n).comp (hπ n))
        ((hQ hC.measurableSet).comp hτ)).compl
    exact (ae_eventually_sampledAnchorPairCounts_agree_of_compact s z P hTarget hVague b hC hCNull).mono
      fun _ hp ↦ hp.mono fun _ hn ↦ not_not.mpr hn
  let S n := {p | A D n (π n p) ≠ A C n (π n p)}
  let T := {p | Q C (τ p) ≠ Q D (τ p)}
  have hLHS n : P.real (S n) ≤ ∫ p, (A U n p : ℝ) ∂μ n := by
    have hSub₀ : S n ⊆ π n ⁻¹' {q | A U n q ≠ 0} := by
      intro p hp hz₀
      exact hp (periodicSampledAnchorPairCount_eq_of_no_diff b (s n) (z n) hD hC.measurableSet (π n p) hz₀)
    have hM : MeasurableSet {q | A U n q ≠ 0} := (measurableSet_eq_fun (hA hU n) measurable_const).compl
    refine (measureReal_mono (μ := P) hSub₀).trans ?_
    rw [measureReal_def, ← Measure.map_apply (hπ n) hM, hFull n]
    exact measureReal_nonzero_count_le_integral (μ n) (hA hU n)
      (integrable_periodicSampledAnchorPairCount b (s n) (z n) hU)
  have hRHS : P.real T ≤ markedPairIntensity.real U := by
    have hSub₀ : T ⊆ τ ⁻¹' {x | Q U x ≠ 0} := by
      intro p hp hz₀
      exact hp (MarkedPoissonSample.orientedPairCount_eq_of_no_diff (τ p) b hD hC.measurableSet
        isBounded_closedBall hUK hz₀).symm
    have hM : MeasurableSet {x | Q U x ≠ 0} := (measurableSet_eq_fun (hQ hU) measurable_const).compl
    refine (measureReal_mono (μ := P) hSub₀).trans ?_
    rw [measureReal_def, ← Measure.map_apply hτ hM, hTarget]
    obtain ⟨hI, hIeq⟩ := MarkedPoissonSample.integral_orientedPairCount_eq_intensity b hU
      measurableSet_closedBall isBounded_closedBall hUK
    exact (measureReal_nonzero_count_le_integral ν (hQ hU) hI).trans_eq hIeq
  have hExpected := hMean δ hδ hδ' W L hW hL hN hScale z hz b (R + 1) (by linarith) hU hUK hUFront
  have hSmallLeft := hExpected.eventually (gt_mem_nhds (hSmall.trans (by linarith : ε / 6 < ε / 3)))
  have hSmallMid := hMid.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))
  filter_upwards [hSmallLeft, hSmallMid] with n hn hm
  change dist (P.real (M D n)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hInc : M D n ⊆ S n ∪ (M C n ∪ T) := by
    intro p hp
    by_contra hNot
    have h₁ : A D n (π n p) = A C n (π n p) := not_not.mp fun hn ↦ hNot (Or.inl hn)
    have h₂ : A C n (π n p) = Q C (τ p) := not_not.mp fun hn ↦ hNot (Or.inr (Or.inl hn))
    have h₃ : Q C (τ p) = Q D (τ p) := not_not.mp fun hn ↦ hNot (Or.inr (Or.inr hn))
    exact hp (h₁.trans (h₂.trans h₃))
  have hBound := measureReal_mono (μ := P) hInc
  have hUnion := measureReal_union_le (μ := P) (S n) (M C n ∪ T)
  have hUnion' := measureReal_union_le (μ := P) (M C n) T
  have hLeft := (hLHS n).trans_lt hn
  linarith only [hBound, hUnion, hUnion', hLeft, hm, hRHS, hSmall, hε]

end NHBandPoisson
