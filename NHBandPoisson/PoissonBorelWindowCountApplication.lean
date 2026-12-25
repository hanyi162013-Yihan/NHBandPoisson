module

public import NHBandPoisson.PoissonBorelWindowCountLimit
public import NHBandPoisson.PoissonUnfoldedOpenWindowMean

/-! Apply the bounded Borel window count limit to the periodic and open
Gaussian block band matrix ensembles. -/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace NHBandPoisson

theorem ringBulkUnfoldedWindowAreaBound_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkUnfoldedWindowAreaBound matrixLaw bulkMeanDensityLimit := by
  intro δ hδ hδ' W L hW hL hN hScale R hR
  obtain ⟨c,hc,hcν⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B,hB,D,hD,M,hUpper,hOpen,hHits⟩ :=
    exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  have hDensity := poisson_unfoldedRingDensity_tendstoUniformlyOn hδ hδ' hc hC hB
    (fun w hw ↦ hcν w (Nat.succ_le_iff.mpr hw)) hUpper W L hW hL hN hScale hR
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDensity 1 zero_lt_one] with n hn z hz U hU hSub
  have hw : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hℓ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hν := hc.trans_le (hcν _ (hW n) z hz)
  dsimp only
  rw [integral_unfoldedRingWindowCount_eq_density hw hℓ z hν hU]
  let d := unfoldedRingDensity (W n) (L n) z
  have hd : Continuous d := ((continuous_finiteRingDensity_toReal hw hℓ).comp
    (continuous_const.add (continuous_id.div_const _))).div_const _
  have hDI : IntegrableOn d U (volume : Measure ℂ) :=
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set hSub
  have hUFin : (volume : Measure ℂ) U≠⊤ := ne_top_of_le_ne_top
    (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hSub)
  have hTwo : IntegrableOn (fun _ : ℂ ↦ (2:ℝ)) U (volume : Measure ℂ) := integrableOn_const hUFin
  change (∫ u in U,d u)≤2*volume.real U
  rw [mul_comm,← show (∫ u in U,(2:ℝ))=volume.real U*2 by rw [setIntegral_const,smul_eq_mul]]
  apply integral_mono_ae hDI hTwo
  filter_upwards [ae_restrict_mem hU] with u hu
  have he := hn (z,u) (show (z,u)∈bulk δ×ˢclosedBall (0:ℂ) R from ⟨hz,hSub hu⟩)
  change dist (1:ℝ) (d u)<1 at he
  rw [dist_comm,Real.dist_eq,abs_lt] at he
  linarith [he.2]

theorem openBulkUnfoldedWindowAreaBound_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkUnfoldedWindowAreaBound openMatrixLaw bulkMeanDensityLimit := by
  intro δ hδ hδ' W L hW hL hN hScale R hR
  obtain ⟨c,hc,hcν⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B,hB,D,hD,M,hUpper,hOpen,hHits⟩ :=
    exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  exact ⟨C/c,div_nonneg hC hc.le,
    poisson_unfoldedOpenWindowMean_le hδ hδ' hc hC
      (fun w hw ↦ hcν w (Nat.succ_le_iff.mpr hw)) hOpen W L hW hL hN hScale hR⟩

theorem BulkUnfoldedWindowAreaBound.of_isBulkMeanDensity
    {M : ∀ W L : ℕ,Measure (BandMatrix W L)} {ν : ℕ→ℂ→ℝ} (hν : IsBulkMeanDensity ν)
    (h : BulkUnfoldedWindowAreaBound M bulkMeanDensityLimit) : BulkUnfoldedWindowAreaBound M ν := by
  intro δ hδ hδ' W L hW hL hN hScale R hR
  obtain ⟨C,hC,hMean⟩ := h δ hδ hδ' W L hW hL hN hScale R hR
  refine ⟨C,hC,?_⟩
  filter_upwards [hMean] with n hn z hz U hU hSub
  have hEq : ν (W n) z=bulkMeanDensityLimit (W n) z :=
    tendsto_nhds_unique ((hν _ (hW n) δ hδ hδ').tendsto_at hz)
      ((isBulkMeanDensity_bulkMeanDensityLimit _ (hW n) δ hδ hδ').tendsto_at hz)
  simpa only [hEq] using hn z hz U hU hSub

theorem bulkPoissonBorelWindowCountVariation_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {ν : ℕ→ℂ→ℝ} (hν : IsBulkMeanDensity ν) (h : BulkPoissonPointProcessLimit ν) :
    BulkPoissonBorelWindowCountVariationLimit matrixLaw ν :=
  bulkPoissonBorelWindowCountVariation_of_pointProcess _ h
    ((ringBulkUnfoldedWindowAreaBound_of_bulkLower hLower).of_isBulkMeanDensity hν)

theorem openBulkPoissonBorelWindowCountVariation_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {ν : ℕ→ℂ→ℝ} (hν : IsBulkMeanDensity ν) (h : OpenChainPoissonLimit ν) :
    BulkPoissonBorelWindowCountVariationLimit openMatrixLaw ν :=
  bulkPoissonBorelWindowCountVariation_of_pointProcess _
    (fun δ hδ hδ' W L z hW hL hz hN hScale ↦ (h δ hδ hδ' W L hW hL hN hScale).2 z hz)
    ((openBulkUnfoldedWindowAreaBound_of_bulkLower hLower).of_isBulkMeanDensity hν)

end NHBandPoisson
