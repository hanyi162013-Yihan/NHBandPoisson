module

public import NHBandPoisson.FiniteRingOpenDensityComparison

/-! Using the periodic unfolding scale, the ordinary open chain has
the same area limit for its unfolded first moment. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem singleCut_unfoldedOpenDensity_tendstoUniformlyOn
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ,0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2),(finiteRingDensity W L z).toReal≤C)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L)
    {R : ℝ} (hR : 0≤R) :
    TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ unfoldedOpenDensity (W n) (L n) p.1 p.2)
      (fun _ ↦ 1) atTop (bulk δ×ˢclosedBall (0:ℂ) R) := by
  have hRing := singleCut_unfoldedRingDensity_tendstoUniformlyOn hδ hδ' hc hC hB hLower hUpper
    W L hW hL hN hScale hR
  have hCmp := finiteRingOpenDensity_tendstoUniformlyOn (δ:=δ/2) (by positivity) (by linarith)
    W L hW hL hN hScale
  have hGeo := singleCut_unfolding_shifts_in_bulk hδ hδ' hc hLower W L hW hL hN hScale hR
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hRing (ε/2) (by positivity),
    hCmp ((ε/2)*c) (by positivity),hGeo] with n hr hcmp hgeo p hp
  let z := p.1
  let u := p.2
  let ν := bulkMeanDensityLimit (W n) z
  let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν)
  let w := z+u/(s:ℂ)
  have hν : c≤ν := hLower (W n) (Nat.succ_le_iff.mp (hW n)) z hp.1
  have hν₀ : 0<ν := hc.trans_le hν
  have hw : w∈bulk (δ/2) := hgeo z hp.1 u hp.2
  have hRO := hcmp w hw
  let dR := unfoldedRingDensity (W n) (L n) z u
  let dO := unfoldedOpenDensity (W n) (L n) z u
  have hOR : |dO-dR|<ε/2 := by
    change |(finiteOpenDensity (W n) (L n) w).toReal/ν-
        (finiteRingDensity (W n) (L n) w).toReal/ν|<ε/2
    rw [← sub_div,abs_div,abs_of_pos hν₀,abs_sub_comm]
    exact (div_lt_iff₀ hν₀).mpr (hRO.trans_le (mul_le_mul_of_nonneg_left hν (by positivity)))
  have hR1 : |dR-1|<ε/2 := by
    have he := hr p hp
    change dist (1:ℝ) dR<ε/2 at he
    rwa [dist_comm,Real.dist_eq] at he
  change dist (1:ℝ) dO<ε
  rw [dist_comm,Real.dist_eq]
  exact (abs_sub_le dO dR 1).trans_lt (by linarith)

theorem poisson_unfoldedOpenDensity_tendstoUniformlyOn
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ,0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2),(finiteRingDensity W L z).toReal≤C)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {R : ℝ} (hR : 0≤R) :
    TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ unfoldedOpenDensity (W n) (L n) p.1 p.2)
      (fun _ ↦ 1) atTop (bulk δ×ˢclosedBall (0:ℂ) R) :=
  singleCut_unfoldedOpenDensity_tendstoUniformlyOn hδ hδ' hc hC hB hLower hUpper W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale) hR

theorem singleCut_unfoldedOpenWindowMean_uniform
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ,0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2),(finiteRingDensity W L z).toReal≤C)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L)
    {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      |(∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
          ∂openMatrixLaw (W n) (L n))-volume.real U|<ε := by
  let V := (volume : Measure ℂ).real (closedBall 0 R)
  have hV : 0≤V := measureReal_nonneg
  let η := ε/(V+1)
  have hη : 0<η := by unfold η; positivity
  have hD := singleCut_unfoldedOpenDensity_tendstoUniformlyOn hδ hδ' hc hC hB hLower hUpper
    W L hW hL hN hScale hR
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD η hη] with n hn z hz U hU hSub
  have hw : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hℓ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hν : 0<bulkMeanDensityLimit (W n) z := hc.trans_le (hLower _ hw z hz)
  let d := unfoldedOpenDensity (W n) (L n) z
  have hd : Continuous d := by
    unfold d unfoldedOpenDensity
    exact ((continuous_finiteOpenDensity_toReal hw hℓ).comp
      (continuous_const.add (continuous_id.div_const _))).div_const _
  dsimp only
  rw [integral_unfoldedOpenWindowCount_eq_density hw hℓ z hν hU]
  apply abs_integral_density_sub_area_lt hd hε hU hSub
  intro u hu
  have he := hn (z,u) (show (z,u)∈bulk δ×ˢclosedBall (0:ℂ) R from ⟨hz,hu⟩)
  simpa only [d,Real.norm_eq_abs,dist_comm,Real.dist_eq] using he.le

theorem poisson_unfoldedOpenWindowMean_uniform
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ,0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2),(finiteRingDensity W L z).toReal≤C)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      |(∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
          ∂openMatrixLaw (W n) (L n))-volume.real U|<ε :=
  singleCut_unfoldedOpenWindowMean_uniform hδ hδ' hc hC hB hLower hUpper W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale) hR hε

theorem unfoldedOpenSingleCutWindowMeanLimit_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    UnfoldedSingleCutWindowMeanLimit openMatrixLaw bulkMeanDensityLimit := by
  intro δ hδ hδ' W L hW hL hN hScale R ε hR hε
  obtain ⟨c,hc,hcν⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B,hB,D,hD,M,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  exact singleCut_unfoldedOpenWindowMean_uniform hδ hδ' hc hC hB
    (fun w hw ↦ hcν w (Nat.succ_le_iff.mpr hw)) hUpper W L hW hL hN hScale hR hε

theorem unfoldedOpenWindowMeanLimit_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    UnfoldedWindowMeanLimit openMatrixLaw bulkMeanDensityLimit :=
  (unfoldedOpenSingleCutWindowMeanLimit_of_bulkLower hLower).of_poissonBandwidth

end NHBandPoisson
