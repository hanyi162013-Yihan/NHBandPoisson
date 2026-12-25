module

public import NHBandPoisson.FiniteProductMeasureReal
public import NHBandPoisson.PeriodicSampledAnchorIntensity
public import NHBandPoisson.PeriodicSampledAnchorRectangleMean
public import NHBandPoisson.MarkedPoissonPairWindowCounts

/-! Mean counts converge in bounded spectral-location windows when
almost every spectral section is a continuity set for the location law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem measureReal_prod_restrict_spectral_eq (μ : Measure ℂ) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] {B : Set ℂ} {D : Set (ℂ × ℝ)}
    (hD : MeasurableSet D) (hSub : D ⊆ B ×ˢ univ) :
    ((μ.restrict B).prod ν).real D = (μ.prod ν).real D := by
  rw [Measure.restrict_prod_eq_prod_univ, measureReal_restrict_apply hD, inter_eq_left.mpr hSub]

def BulkPeriodicSampledAnchorPairMean : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (b : Bool) (R : ℝ), 0 ≤ R →
    ∀ {D : Set (ℂ × ℝ)}, MeasurableSet D → D ⊆ closedBall (0 : ℂ) R ×ˢ univ →
      (∀ᵐ w ∂(volume : Measure ℂ), uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' D)) = 0) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ ∫ p, (periodicSampledAnchorPairCount b (s n) (z n) D p : ℝ)
        ∂fullOrientedLineAnchorLaw (W n) (L n)) atTop (𝓝 (markedPairIntensity.real D))

theorem bulkPeriodicSampledAnchorPairMean_of_windowMean
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) : BulkPeriodicSampledAnchorPairMean := by
  intro δ hδ hδ' W L hW hL hN hScale z hz b R hR D hD hSub hFront
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let K := closedBall (0 : ℂ) R
  let μ n := periodicRankSpectralIntensity (W := W n) (L := L n) b (s n) (z n)
  let σ := (volume : Measure ℂ).restrict K
  let ν n := (uniformRingBlockCoordinateLaw (L n) : Measure ℝ)
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  have hLtop := tendsto_ringBlockCount_atTop_of_poissonScale W L hW hL hN hScale
  have hGrid : Tendsto (fun n ↦ (σ.prod (ν n)).real D) atTop (𝓝 ((σ.prod uniformBlockLocationLaw).real D)) := by
    simp_rw [measureReal_prod_apply_sections _ _ hD]
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (measurable_measure_prodMk_left hD).ennreal_toReal.aestronglyMeasurable)
      (integrable_const _)
    · intro n
      apply ae_of_all
      intro w
      change ‖(ν n).real (Prod.mk w ⁻¹' D)‖ ≤ 1
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (μ := ν n) (subset_univ _)).trans_eq (by simp [measureReal_def])
    · filter_upwards [ae_restrict_of_ae hFront] with w hw
      exact tendsto_real_uniformRingBlockCoordinateLaw L hLtop hw
  have hTarget : (σ.prod uniformBlockLocationLaw).real D = markedPairIntensity.real D :=
    measureReal_prod_restrict_spectral_eq _ _ hD hSub
  rw [hTarget] at hGrid
  have hGap : Tendsto (fun n ↦ ((μ n).prod (ν n)).real D - (σ.prod (ν n)).real D) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hMean δ hδ hδ' W L hW hL hN hScale R (ε / 2) hR (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, ← measureReal_prod_restrict_spectral_eq (μ n) (ν n) hD hSub]
    refine (abs_measureReal_prod_sub_le_of_sections ((μ n).restrict K) σ (ν n) hD ?_).trans_lt (half_lt_self hε)
    intro t
    let U := (fun w : ℂ ↦ (w, t)) ⁻¹' D
    have hU : MeasurableSet U := (measurable_id.prodMk measurable_const) hD
    have hUK : U ⊆ K := fun _ hu ↦ (hSub hu).1
    change |((μ n).restrict K).real U - ((volume : Measure ℂ).restrict K).real U| ≤ ε / 2
    rw [measureReal_restrict_apply hU, measureReal_restrict_apply hU, inter_eq_left.mpr hUK,
      real_periodicRankSpectralIntensity_eq_mean b (s n) (z n) hU]
    exact (hn (z n) (hz n) U hU hUK).le
  have h := hGap.add hGrid
  simp only [sub_add_cancel, zero_add] at h
  simp_rw [← real_periodicSampledAnchorIntensity_eq_integral b _ _ hD, periodicSampledAnchorIntensity_eq_prod]
  exact h

end NHBandPoisson
