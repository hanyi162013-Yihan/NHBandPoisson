module

public import NHBandPoisson.BulkAffineSwitchWindowCoupling

/-! Converging interval endpoints satisfy the window stability
condition away from the two limiting endpoints. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

theorem eventually_lt_iff_of_tendsto_of_ne {X Y : ℕ → ℝ} {x y : ℝ}
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y)) (hxy : x ≠ y) :
    ∀ᶠ n in atTop, X n < Y n ↔ x < y := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (hX.eventually_lt hY h).mono fun _ hn ↦ iff_of_true hn h
  · exact (hY.eventually_lt hX h).mono fun _ hn ↦ iff_of_false hn.not_gt h.not_gt

theorem eventually_mem_moving_Ioo_iff {X l u : ℕ → ℝ} {x a b : ℝ}
    (hX : Tendsto X atTop (𝓝 x)) (hl : Tendsto l atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 b))
    (hxa : x ≠ a) (hxb : x ≠ b) :
    ∀ᶠ n in atTop, X n ∈ Ioo (l n) (u n) ↔ x ∈ Ioo a b := by
  filter_upwards [eventually_lt_iff_of_tendsto_of_ne hl hX hxa.symm,
    eventually_lt_iff_of_tendsto_of_ne hX hu hxb] with n h₀ h₁
  exact and_congr h₀ h₁

set_option maxHeartbeats 12000000 in
theorem exists_bandMovingAffineIntervalWindowFamilyCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I J : Type*} [Countable I] [Countable J]
    (aₙ uₙ : ℕ → I → ℂ) (rₙ : ℕ → I → ℝ)
    (huₙ : ∀ n i, ‖uₙ n i‖ = 1) (hrₙ : ∀ n i, 0 < rₙ n i)
    (a u : I → ℂ) (r : I → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 < r i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i)))
    (hR : ∀ i, Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i)))
    (lₙ bₙ : ℕ → I → J → ℝ) (l b : I → J → ℝ)
    (hOrd : ∀ i j, l i j < b i j)
    (hLₙ : ∀ i j, Tendsto (fun n ↦ lₙ n i j) atTop (𝓝 (l i j)))
    (hBₙ : ∀ i j, Tendsto (fun n ↦ bₙ n i j) atTop (𝓝 (b i j))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, ∀ i j, ∀ᶠ n in atTop, ∀ v : Bool,
        (bandAffineSegmentTieTimes (s n) (z n) (aₙ n i) (uₙ n i) (rₙ n i) (cutPairView (p.2 n) v) ∩
          Ioo (lₙ n i j) (bₙ n i j)).ncard =
          ((affineNearestTieTimes (radialSpectralPoint p.1.1) (a i) (u i) ∩ Ioo 0 (r i)) ∩ Ioo (l i j) (b i j)).ncard := by
  apply exists_bandMovingAffineSwitchWindowFamilyCoupling hOrder hδ hδ' W L hW hL hN hScale z hz
    aₙ uₙ rₙ huₙ hrₙ a u r hu hr hA hU hR
    (fun n i j ↦ Ioo (lₙ n i j) (bₙ n i j)) (fun i j ↦ Ioo (l i j) (b i j))
  · intro i j
    rw [frontier_Ioo (hOrd i j)]
    exact measure_mono_null inter_subset_left (((Set.finite_singleton (b i j)).insert (l i j)).countable.measure_zero _)
  · intro i j t ht X hX
    have ht' : t ≠ l i j ∧ t ≠ b i j := by
      simpa only [frontier_Ioo (hOrd i j),mem_insert_iff,mem_singleton_iff,not_or] using ht
    exact eventually_mem_moving_Ioo_iff hX (hLₙ i j) (hBₙ i j) ht'.1 ht'.2

end NHBandPoisson
