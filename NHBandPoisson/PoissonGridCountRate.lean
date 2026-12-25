module

public import NHBandPoisson.PlanarGridFrontierArea
public import NHBandPoisson.PlanarPoissonBorelWindowCounts

/-! Joint Poisson approximation on square grids whose resolution can
increase with the size of the matrix. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

theorem borelWindowCountVectorLaw_planarGridCell {R : ℝ} (hR : 0<R) {m : ℕ} (hm : 0<m) :
    PlanarPoissonSample.borelWindowCountVectorLaw (planarGridCell R m)=
      poissonCountVectorLaw (fun _ : Fin m×Fin m ↦ (ENNReal.ofReal ((2*R/(m:ℝ))^2)).toNNReal) := by
  rw [PlanarPoissonSample.borelWindowCountVectorLaw_eq_product (measurableSet_planarGridCell R m)
    (fun i ↦ (isCompact_closedBall (0:ℂ) (2*R)).isBounded.subset (planarGridCell_subset_closedBall hR.le hm i))]
  · unfold planarPoissonWindowCountVectorLaw poissonCountVectorLaw
    simp_rw [volume_planarGridCell hR.le]
  · intro i j hij
    rw [(Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_planarGridCell hR.le m hij)),measure_empty]

def BulkGridCountPoissonRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ m : ℕ,0<m → m≤W n*L n →
        ∀ S : Set ((Fin m×Fin m)→ℕ),
        let N := W n*L n
        let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
        |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z (planarGridCell R m)).real S-
          (poissonCountVectorLaw
            (fun _ : Fin m×Fin m ↦ (ENNReal.ofReal ((2*R/(m:ℝ))^2)).toNNReal)).real S|≤
          H*((m:ℝ)/(N:ℝ)+poissonBandwidthRatio (W n) N^(1/4:ℝ))

theorem bulkGridCountPoissonRate_of_uniformWindowFamily
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hBulk : BulkUniformWindowFamilyPoissonRate.{0} μ) :
    BulkGridCountPoissonRate μ := by
  intro δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨H,hH,hBulk⟩ := hBulk δ (2*R) hδ hδ' (by positivity) W L hW hL hN hScale
  let C := H*(16*(R+1)+1)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hBulk,hN.eventually_ge_atTop 1] with n hn hnN
  intro z hz m hm hmN S N s
  let r := (N:ℝ)⁻¹
  let γ := poissonBandwidthRatio (W n) N^(1/4:ℝ)
  let Q := volume.real (windowFrontierUnion r (planarGridCell R m))
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hmr : (m:ℝ)*r≤1 := by
    unfold r
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ hN₀).mpr (by exact_mod_cast hmN)
  have hQ := volumeReal_gridFrontierUnion_le hR.le (inv_nonneg.mpr hN₀.le) hm hmr
  have he := hn z hz (Fin m×Fin m) (planarGridCell R m) (measurableSet_planarGridCell R m)
    (planarGridCell_subset_closedBall hR.le hm) S
  rw [← borelWindowCountVectorLaw_planarGridCell hR hm]
  refine he.trans ?_
  change H*(Q+γ)≤C*((m:ℝ)/(N:ℝ)+γ)
  have hm₀ : 0≤(m:ℝ)*r := by unfold r; positivity
  have hγ : 0≤γ := Real.rpow_nonneg (poissonBandwidthRatio_nonneg _ hnN) _
  rw [div_eq_mul_inv]
  calc
    _≤H*(16*(R+1)*((m:ℝ)*r)+γ) :=
      mul_le_mul_of_nonneg_left (add_le_add hQ le_rfl) hH.le
    _≤H*((16*(R+1)+1)*((m:ℝ)*r+γ)) := by
      apply mul_le_mul_of_nonneg_left _ hH.le
      nlinarith only [hm₀,mul_nonneg (show 0≤16*(R+1) by positivity) hγ]
    _=C*((m:ℝ)*r+γ) := by unfold C; ring

/-- At sublinear grid resolution the entire count-vector law tends to
the independent Poisson target, even for moving count events. -/
theorem tendsto_gridCountPoissonError_of_rate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hRate : BulkGridCountPoissonRate μ)
    {δ R : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hR : 0<R)
    (W L m : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hm : ∀ n,0<m n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (hGrid : Tendsto (fun n ↦ (m n:ℝ)/((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) (S : ∀ n,Set ((Fin (m n)×Fin (m n))→ℕ)) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s (z n) (planarGridCell R (m n))).real (S n)-
        (poissonCountVectorLaw
          (fun _ : Fin (m n)×Fin (m n) ↦ (ENNReal.ofReal ((2*R/(m n:ℝ))^2)).toNNReal)).real (S n)|)
      atTop (𝓝 0) := by
  obtain ⟨H,_,hRate⟩ := hRate δ R hδ hδ' hR W L hW hL hN hScale
  have hQuarter : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const (q:=1/4) (by positivity)).tendsto (0:ℝ) |>.comp hScale
    simpa only [Function.comp_def,Real.zero_rpow (by norm_num : (1/4:ℝ)≠0)] using h
  have hUpper : Tendsto (fun n ↦ H*((m n:ℝ)/((W n*L n:ℕ):ℝ)+
      poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hGrid.add hQuarter).const_mul H
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hUpper
  filter_upwards [hRate,(tendsto_order.mp hGrid).2 1 zero_lt_one] with n hn hRatio
  have hN₀ : (0:ℝ)<((W n*L n:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n))
  have hle : m n≤W n*L n := by exact_mod_cast ((div_lt_one₀ hN₀).mp hRatio).le
  exact hn (z n) (hz n) (m n) (hm n) hle (S n)

end NHBandPoisson
