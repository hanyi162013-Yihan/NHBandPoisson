module

public import NHBandPoisson.GridWindowFamilyPoissonMatching
public import NHBandPoisson.GridWindowFamilyFrontierArea
public import NHBandPoisson.GrowingWindowFamilyPoissonRate

/-! A uniform spatial matching bound for finite families of moving
observation windows in the original band matrix ensembles. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

universe u

def BulkGrowingWindowFamilyPoissonMatchingRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) (2*R+1)≤a →
        ∀ z∈bulk δ,∀ m : ℕ,0<m → m≤W n*L n → ∀ k : ℕ,2*R<(k:ℝ) →
          ∀ (I : Type u) [Fintype I],∀ U : I→Set ℂ,
            (∀ i,MeasurableSet (U i)) → (∀ i,U i⊆planarRectangle (-R) R (-R) R) →
              let N := W n*L n
              let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
              FullPlanarWindowFamilyPoissonMatching (μ (W n) (L n)) s z U k (4*R/(m:ℝ))
                (H*(volume.real (windowFrontierUnion (N:ℝ)⁻¹ U)+
                  (1+R)*((m:ℝ)/(N:ℝ))+poissonObservationErrorScale (W n) N (2*R+1)))

set_option maxHeartbeats 2000000 in
theorem bulkGrowingWindowFamilyPoissonMatchingRate_of_counts
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hCount : BulkGrowingWindowFamilyPoissonRate.{u} μ)
    (hNull : ∀ W L : ℕ,0<W → 0<L → ∀ s>0,∀ z : ℂ,∀ B : Set ℂ,
      MeasurableSet B → volume B=0 → ∀ᵐ A ∂μ W L,scaledBandWindowCount s z B A=0)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkGrowingWindowFamilyPoissonMatchingRate.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨H,hH,a,ha,hCount⟩ := hCount δ hδ hδ' W L hW hL hN hScale
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  refine ⟨16*H,by positivity,a,ha,?_⟩
  filter_upwards [hCount] with n hn
  intro R hR hSmall z hz m hm hmN k hk I _ U hU hUR N s
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N from Nat.mul_pos hW₀ hL₀)
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hLower _ (hW n) z hz)))
  have hUk (i : I) : U i⊆ball (0:ℂ) k :=
    (hUR i).trans (planarSquare_subset_closedBall.trans (closedBall_subset_ball hk))
  refine fullPlanarWindowFamilyPoissonMatching_of_jointGridCounts _ s z hR.le hm hU hUR k hUk
    (hNull _ _ hW₀ hL₀ s hs z) ?_
  intro S
  let B (a : I × (Fin m × Fin m)) := U a.1 ∩ planarGridCell R m a.2
  have hB₁ (a : I × (Fin m × Fin m)) : MeasurableSet (B a) := (hU a.1).inter (measurableSet_planarGridCell _ _ _)
  have hBR (a : I × (Fin m × Fin m)) : B a⊆closedBall (0:ℂ) (2*R) :=
    inter_subset_left.trans ((hUR a.1).trans planarSquare_subset_closedBall)
  refine (hn (2*R) (by positivity) hSmall z hz (I × (Fin m × Fin m)) B hB₁ hBR S).trans ?_
  let r := (N:ℝ)⁻¹
  let V := volume.real (windowFrontierUnion r U)
  let G := (1+R)*((m:ℝ)/(N:ℝ))
  let θ := poissonObservationErrorScale (W n) N (2*R+1)
  have hmr : (m:ℝ)*r≤1 := by
    change (m:ℝ)*(N:ℝ)⁻¹≤1
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ hN₀).mpr (by exact_mod_cast hmN)
  have hF : volume.real (windowFrontierUnion r B)≤V+16*G := by
    simpa only [B,V,G,div_eq_mul_inv,add_comm 1 R,mul_assoc] using
      volumeReal_windowFrontierUnion_family_inter_grid_le hR.le (inv_nonneg.mpr hN₀.le) hm hmr hUR
  have hV : 0≤V := measureReal_nonneg
  have hθ : 0≤θ := poissonObservationErrorScale_nonneg _ _ (by positivity)
  change H*(volume.real (windowFrontierUnion r B)+θ)≤(16*H)*(V+G+θ)
  calc
    _≤H*(V+16*G+θ) := mul_le_mul_of_nonneg_left (add_le_add hF le_rfl) hH.le
    _≤16*H*(V+G+θ) := by nlinarith only [mul_nonneg hH.le hV,mul_nonneg hH.le hθ]

end NHBandPoisson
