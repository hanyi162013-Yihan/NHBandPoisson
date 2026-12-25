module

public import NHBandPoisson.BulkRingDiskQuarterRootRate
public import NHBandPoisson.BulkRingLaplaceQuarterRootRate
public import NHBandPoisson.SingleCutDiskCountRate
public import NHBandPoisson.SingleCutLipschitzLaplaceRate

/-! The single seam has a smaller error than the periodic
Poisson approximation under Theorem 1.4's bandwidth. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology NNReal

namespace NHBandPoisson

theorem eventually_singleCutBandwidthRatio_le_poissonQuarterRoot
    (W L : ℕ→ℕ) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,singleCutBandwidthRatio (W n) (W n*L n)≤
      poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ) := by
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hLog.eventually_ge_atTop 1,hN.eventually_ge_atTop 1,
    (tendsto_order.mp hScale).2 1 zero_lt_one] with n hn hn' hβ
  let β := poissonBandwidthRatio (W n) (W n*L n)
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg _ hn'
  calc
    _≤β^2 := singleCutBandwidthRatio_le_poissonBandwidthRatio_sq _ _ hn
    _≤β := by rw [pow_two]; exact mul_le_of_le_one_right hβ₀ hβ.le
    _≤Real.sqrt (Real.sqrt β) := (roots_le_quarterRoot hβ₀ hβ.le).1
    _=_ := sqrt_sqrt_eq_rpow_quarter hβ₀

abbrev BulkOpenDiskQuarterRootRate (I : Type*) [Fintype I] : Prop :=
  BulkDiskQuarterRootRate openMatrixLaw I

abbrev BulkOpenLaplaceQuarterRootRate : Prop :=
  BulkLaplaceQuarterRootRate (openSpectralLaplace bulkMeanDensityLimit)

theorem bulkOpenDiskQuarterRootRate_of_periodic_and_cut {I : Type*} [Fintype I]
    (hRing : BulkRingDiskQuarterRootRate I)
    (hCut : BulkCutPairDiskCountRate I bulkMeanDensityLimit) :
    BulkOpenDiskQuarterRootRate I := by
  intro δ R hδ hδ' hR
  obtain ⟨C,hC,hRing⟩ := hRing δ R hδ hδ' hR
  obtain ⟨D,hD,hCut⟩ := hCut δ R hδ hδ' hR
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [hRing W L hW hL hN hScale,
    hCut W L hW hL hN (singleCutBandwidthScale_of_poisson hN hScale),
    eventually_singleCutBandwidthRatio_le_poissonQuarterRoot W L hN hScale] with n hnRing hnCut hnRate
  intro z hz u r hr hGeom hDis S s B
  let P := (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S
  let Q := (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S
  let T := (planarPoissonWindowCountVectorLaw B).real S
  let β := poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ)
  have hQT : |P-Q|≤D*singleCutBandwidthRatio (W n) (W n*L n) := hnCut z hz u r hr hGeom S
  have hPT : |P-T|≤C*β := hnRing z hz u r hr hGeom hDis S
  have hQT' : |Q-P|≤D*β := by
    rw [abs_sub_comm Q P]
    exact hQT.trans (mul_le_mul_of_nonneg_left hnRate hD.le)
  change |Q-T|≤(C+D)*β
  exact ((abs_sub_le Q P T).trans (add_le_add hQT' hPT)).trans_eq (by ring)

theorem bulkOpenLaplaceQuarterRootRate_of_periodic_and_cut
    (hRing : BulkRingLaplaceQuarterRootRate)
    (hCut : BulkCutPairLipschitzLaplaceRate bulkMeanDensityLimit) :
    BulkOpenLaplaceQuarterRootRate := by
  intro δ R hδ hδ' hR
  obtain ⟨C,hC,hRing⟩ := hRing δ R hδ hδ' hR
  obtain ⟨D,hD,hCut⟩ := hCut δ R hδ hδ' hR
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [hRing W L hW hL hN hScale,
    hCut W L hW hL hN (singleCutBandwidthScale_of_poisson hN hScale),
    eventually_singleCutBandwidthRatio_le_poissonQuarterRoot W L hN hScale] with n hnRing hnCut hnRate
  intro z hz f K hf hfCpt hf₀ hSupp
  let P := ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f
  let Q := openSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f
  let T := unitPlanarPoissonLaplace f
  let β := poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ)
  let F := 1+(K:ℝ)+(∫ w,f w)
  have hF : 0≤F := add_nonneg (add_nonneg zero_le_one K.coe_nonneg) (integral_nonneg hf₀)
  have hQT : |P-Q|≤D*F*singleCutBandwidthRatio (W n) (W n*L n) := hnCut z hz hf hfCpt hf₀ hSupp
  have hPT : |P-T|≤C*F*β := hnRing z hz hf hfCpt hf₀ hSupp
  have hQT' : |Q-P|≤D*F*β := by
    rw [abs_sub_comm Q P]
    exact hQT.trans (mul_le_mul_of_nonneg_left hnRate (mul_nonneg hD.le hF))
  change |Q-T|≤(C+D)*F*β
  exact ((abs_sub_le Q P T).trans (add_le_add hQT' hPT)).trans_eq (by ring)

end NHBandPoisson
