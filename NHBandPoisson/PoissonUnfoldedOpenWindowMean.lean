module

public import NHBandPoisson.PoissonUnfoldedRingWindowMean
public import NHBandPoisson.OpenPointwiseProfileLaw

/-! A uniform area bound for unfolded counts in arbitrary bounded
Borel windows, using the same scale for the open and periodic laws. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem expectedSpectrum_open_eq_density {W L : ℕ} (hW : 0<W) (hL : 0<L) :
    expectedSpectrum (openMatrixLaw W L) =
      (volume : Measure ℂ).withDensity (fun z ↦ ((W*L:ℕ):ℝ≥0∞)*finiteOpenDensity W L z) :=
  expectedSpectrum_eq_density_of_lintegral_test _
    ((measurable_gaussianSpectrumDensity _ _).const_mul _) hW hL
    (lintegral_finiteOpenDensity_mul_test_eq hW hL)

theorem integral_scaledOpenWindowCount_eq_density {W L : ℕ} (hW : 0<W) (hL : 0<L)
    {s : ℝ} (hs : 0<s) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂openMatrixLaw W L)=
      (((W*L:ℕ):ℝ)/s^2)*(∫ u in B,(finiteOpenDensity W L (z+u/(s:ℂ))).toReal) :=
  integral_scaledBandWindowCount_eq_density _ ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    (finiteOpenDensity_ne_top hW hL) (expectedSpectrum_open_eq_density hW hL) hs z hB

/-- The mean density after unfolding the open chain at the periodic
infinite-volume density of the center. -/
noncomputable def unfoldedOpenDensity (W L : ℕ) (z u : ℂ) : ℝ :=
  (finiteOpenDensity W L
    (z+u/(Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z):ℂ))).toReal/
      bulkMeanDensityLimit W z

theorem integral_unfoldedOpenWindowCount_eq_density {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (z : ℂ) (hν : 0<bulkMeanDensityLimit W z) {B : Set ℂ} (hB : MeasurableSet B) :
    let s := Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)
    (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂openMatrixLaw W L)=
      ∫ u in B,unfoldedOpenDensity W L z u :=
  integral_scaledBandWindowCount_eq_normalizedDensity hW hL _
    ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    (finiteOpenDensity_ne_top hW hL) (expectedSpectrum_open_eq_density hW hL) z hν hB

theorem poisson_ringBlocks_tendsto (W L : ℕ → ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto L atTop atTop := by
  have hSmall := poissonWidthLog_div_ringBlocks_tendsto W L hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [(tendsto_order.1 hSmall).2 1 zero_lt_one,hLog.eventually_ge_atTop (M:ℝ)] with n hs hM
  have hW₁ : 1≤(W n:ℝ) := by exact_mod_cast hW n
  have hL₀ : 0<(L n:ℝ) := by exact_mod_cast (show 0<L n from (by decide : 0<4).trans_le (hL n))
  have he := (div_lt_iff₀ hL₀).mp hs
  have hML : (M:ℝ)≤L n := calc
    (M:ℝ)≤Real.log ((W n*L n:ℕ):ℝ) := hM
    _≤(W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hW₁ ((Nat.cast_nonneg M).trans hM)
    _≤L n := by simpa only [one_mul] using he.le
  exact_mod_cast hML

theorem singleCut_unfolding_shifts_in_bulk {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L) {R : ℝ} (hR : 0≤R) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ u∈closedBall (0:ℂ) R,
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      z+u/(s:ℂ)∈bulk (δ/2) := by
  let t (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*c)
  obtain ⟨ht,htTop,_⟩ := singleCut_unfoldingScale hc W L (fun _ ↦ c) hW hL (fun _ ↦ le_rfl) hN hScale
  filter_upwards [htTop.eventually_ge_atTop (8*R/δ)] with n htBig z hz u hu
  let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
  have hts : t n≤s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (hLower _ (Nat.succ_le_iff.mp (hW n)) z hz) (Nat.cast_nonneg _))
  have hs : 0<s := (ht n).trans_le hts
  have hU : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hu
  have hRt : R/t n≤δ/8 := by
    apply (div_le_iff₀ (ht n)).mpr
    have h := (div_le_iff₀ hδ).mp htBig
    linarith
  have hGeo : (‖u‖+0)/s≤δ/8 := by
    rw [add_zero]
    exact ((div_le_div_of_nonneg_right hU hs.le).trans
      (div_le_div_of_nonneg_left hR (ht n) hts)).trans hRt
  intro _
  apply unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hGeo
  rw [zero_div]
  exact mem_closedBall_self le_rfl

theorem poisson_unfolding_shifts_in_bulk {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) {R : ℝ} (hR : 0≤R) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ u∈closedBall (0:ℂ) R,
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      z+u/(s:ℂ)∈bulk (δ/2) :=
  singleCut_unfolding_shifts_in_bulk hδ hδ' hc hLower W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale) hR

theorem poisson_unfoldedOpenWindowMean_le
    {δ c C : ℝ} {M : ℕ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : OpenBulkDensityUpper δ C M)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) {R : ℝ} (hR : 0≤R) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      (∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
        ∂openMatrixLaw (W n) (L n))≤(C/c)*volume.real U := by
  have hGeo := poisson_unfolding_shifts_in_bulk hδ hδ' hc hLower W L hW hL hN hScale hR
  have hLength := (poisson_ringBlocks_tendsto W L hW hL hN hScale).eventually_ge_atTop M
  filter_upwards [hGeo,hLength] with n hn hM z hz U hU hSub
  let N : ℝ := ((W n*L n:ℕ):ℝ)
  let ν := bulkMeanDensityLimit (W n) z
  let s := Real.sqrt (N*ν)
  let d (u : ℂ) := (finiteOpenDensity (W n) (L n) (z+u/(s:ℂ))).toReal
  have hw : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hℓ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<N := by dsimp only [N]; exact_mod_cast Nat.mul_pos hw hℓ
  have hcν : c≤ν := hLower _ hw z hz
  have hν : 0<ν := hc.trans_le hcν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ hν)
  have hs₂ : s^2=N*ν := Real.sq_sqrt (mul_nonneg hN₀.le hν.le)
  have hd : Continuous d := (continuous_finiteOpenDensity_toReal hw hℓ).comp
      (continuous_const.add (continuous_id.div_const _))
  have hDI : IntegrableOn d U (volume : Measure ℂ) :=
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set hSub
  have hUFin : (volume : Measure ℂ) U≠⊤ := ne_top_of_le_ne_top
    (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hSub)
  have hCI : IntegrableOn (fun _ : ℂ ↦ C) U (volume : Measure ℂ) := integrableOn_const hUFin
  have hInt : (∫ u in U,d u)≤volume.real U*C := by
    rw [← show (∫ u in U,C)=volume.real U*C by rw [setIntegral_const,smul_eq_mul]]
    apply integral_mono_ae hDI hCI
    filter_upwards [ae_restrict_mem hU] with u hu
    have h := hUpper _ _ hw hM _ (hn z hz u (hSub hu))
    exact (ENNReal.toReal_le_of_le_ofReal hC h)
  change (∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
    ∂openMatrixLaw (W n) (L n))≤_
  rw [integral_scaledOpenWindowCount_eq_density hw hℓ hs z hU]
  change (N/s^2)*(∫ u in U,d u)≤(C/c)*volume.real U
  rw [hs₂,div_mul_cancel_left₀ hN₀.ne']
  calc
    ν⁻¹*(∫ u in U,d u)≤ν⁻¹*(volume.real U*C) :=
      mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hν.le)
    _=volume.real U*(C/ν) := by ring
    _≤volume.real U*(C/c) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC hc hcν) measureReal_nonneg
    _=(C/c)*volume.real U := mul_comm _ _

end NHBandPoisson
