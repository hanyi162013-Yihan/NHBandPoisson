module

public import NHBandPoisson.GridWindowPoissonMatching
public import NHBandPoisson.GrowingWindowFamilyPoissonRate

/-! A joint spectral and Poisson law with a quantitative probability
of matching the points in a possibly growing observation window. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def BulkGrowingWindowPoissonMatchingRate (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∃ H > 0, ∃ a > 0, ∀ᶠ n in atTop, ∀ R > 0,
        poissonObservationErrorScale (W n) (W n * L n) (2*R+1) ≤ a →
        ∀ z ∈ bulk δ, ∀ m : ℕ, 0 < m → m ≤ W n * L n →
          ∀ U : Set ℂ, MeasurableSet U → U ⊆ planarRectangle (-R) R (-R) R →
            let N := W n * L n
            let s := Real.sqrt ((N:ℝ) * bulkMeanDensityLimit (W n) z)
            FiniteWindowPoissonMatching (μ (W n) (L n))
              (fun A j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) U (4*R/(m:ℝ))
              (H*(volume.real (thickening (N:ℝ)⁻¹ (frontier U))+
                (1+R)*((m:ℝ)/(N:ℝ))+poissonObservationErrorScale (W n) N (2*R+1)))

set_option maxHeartbeats 1800000 in
theorem bulkGrowingWindowPoissonMatchingRate_of_counts
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} [∀ W L, IsProbabilityMeasure (μ W L)]
    (hCount : BulkGrowingWindowFamilyPoissonRate.{0} μ)
    (hNull : ∀ W L : ℕ, 0 < W → 0 < L → ∀ s > 0, ∀ z : ℂ, ∀ B : Set ℂ,
      MeasurableSet B → volume B = 0 → ∀ᵐ A ∂μ W L, scaledBandWindowCount s z B A = 0)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkGrowingWindowPoissonMatchingRate μ := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨H,hH,a,ha,hCount⟩ := hCount δ hδ hδ' W L hW hL hN hScale
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  refine ⟨16*H,by positivity,a,ha,?_⟩
  filter_upwards [hCount] with n hn
  intro R hR hSmall z hz m hm hmN U hU hUR N s
  have hW₀ : 0 < W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0 < L n := (by decide : 0 < 4).trans_le (hL n)
  have hN₀ : 0 < (N:ℝ) := by
    exact_mod_cast (show 0 < N from Nat.mul_pos hW₀ hL₀)
  have hs : 0 < s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hLower _ (hW n) z hz)))
  refine gridWindowPoissonMatching_of_counts _ s z hR.le hm (Equiv.refl _) hU hUR
    (hNull _ _ hW₀ hL₀ s hs z) ?_
  intro S
  let P (i : Fin m × Fin m) := U ∩ planarGridCell R m i
  have hMem (i : Fin m × Fin m) : P i ⊆ closedBall (0:ℂ) (2*R) :=
    inter_subset_left.trans (hUR.trans planarSquare_subset_closedBall)
  have hP (i : Fin m × Fin m) : MeasurableSet (P i) := hU.inter (measurableSet_planarGridCell R m i)
  refine (hn (2*R) (by positivity) hSmall z hz (Fin m × Fin m) P hP hMem S).trans ?_
  let r := (N:ℝ)⁻¹
  let V := volume.real (thickening r (frontier U))
  let G := (1+R)*((m:ℝ)/(N:ℝ))
  let θ := poissonObservationErrorScale (W n) N (2*R+1)
  have hmr : (m:ℝ)*r ≤ 1 := by
    change (m:ℝ)*(N:ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ hN₀).mpr (by exact_mod_cast hmN)
  have hF : volume.real (windowFrontierUnion r P) ≤ V+16*G := by
    simpa only [P,V,G,div_eq_mul_inv,add_comm 1 R,mul_assoc] using
      volumeReal_windowFrontierUnion_inter_grid_le hR.le (inv_nonneg.mpr hN₀.le) hm hmr hUR
  have hV : 0 ≤ V := measureReal_nonneg
  have hθ : 0 ≤ θ := poissonObservationErrorScale_nonneg _ _ (by positivity)
  change H*(volume.real (windowFrontierUnion r P)+θ) ≤ (16*H)*(V+G+θ)
  calc
    _ ≤ H*(V+16*G+θ) := mul_le_mul_of_nonneg_left (add_le_add hF le_rfl) hH.le
    _ ≤ 16*H*(V+G+θ) := by
      nlinarith only [mul_nonneg hH.le hV,mul_nonneg hH.le hθ]

end NHBandPoisson
