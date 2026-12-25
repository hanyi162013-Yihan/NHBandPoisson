module

public import NHBandPoisson.PoissonRingDensityRate
public import NHBandPoisson.PoissonUnfoldingScale
public import NHBandPoisson.BulkDensityUnfoldingModulus

/-! The finite mean density is uniformly flat after unfolding on each
fixed compact observation region, at all bulk centers. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 1200000 in
theorem singleCut_unfoldedRingDensity_approximation
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ,0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2),(finiteRingDensity W L z).toReal≤C)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L)
    {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ u∈closedBall (0:ℂ) R,
      |(finiteRingDensity (W n) (L n)
        (z+u/(Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z):ℂ))).toReal-
        bulkMeanDensityLimit (W n) z|<ε := by
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let t (n : ℕ) := Real.sqrt (N n*c)
  let s (n : ℕ) (z : ℂ) := Real.sqrt (N n*bulkMeanDensityLimit (W n) z)
  obtain ⟨ht,htTop,htRatio⟩ := singleCut_unfoldingScale hc W L (fun _ ↦ c) hW hL (fun _ ↦ le_rfl) hN hScale
  obtain ⟨θ,hθ,hMod⟩ :=
    bulkMeanDensityLimit_unfolding_modulus hδ hδ' hC hB hUpper (ε/2) (by positivity)
  have hRank := finiteRingDensity_tendstoUniformlyOn_of_widthLogRatio (δ:=δ/2)
    (by positivity) (by linarith) W L hW hL hN
    (singleCutBandwidthScale_widthLogRatio hW hL hScale) (ε/2) (by positivity)
  have hRatio : Tendsto (fun n ↦ R*((W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))/t n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using htRatio.const_mul R
  filter_upwards [hRank,(tendsto_order.1 hRatio).2 θ hθ,
    htTop.eventually_ge_atTop (8*R/δ)] with n hRnk hRatioSmall htBig z hz u hu
  have hw : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hcν := hLower (W n) hw z hz
  have hN₀ : 0≤N n := Nat.cast_nonneg _
  have hts : t n≤s n z := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcν hN₀)
  have hs : 0<s n z := (ht n).trans_le hts
  have hU : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hu
  have hRt : R/t n≤δ/8 := by
    apply (div_le_iff₀ (ht n)).mpr
    have h := (div_le_iff₀ hδ).mp htBig
    linarith
  have hGeo : (‖u‖+0)/s n z≤δ/8 := by
    rw [add_zero]
    calc
      ‖u‖/s n z≤R/s n z := div_le_div_of_nonneg_right hU hs.le
      _≤R/t n := div_le_div_of_nonneg_left hR (ht n) hts
      _≤δ/8 := hRt
  let ζ := u/(s n z:ℂ)
  have hShiftBulk : z+ζ∈bulk (δ/2) := by
    apply unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hGeo
    rw [zero_div]
    exact mem_closedBall_self le_rfl
  have hNorm : ‖ζ‖=‖u‖/s n z := by
    unfold ζ
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have hShiftSmall : ‖ζ‖*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))≤θ := by
    rw [hNorm]
    calc
      (‖u‖/s n z)*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))≤
          (R/t n)*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ))) := by
        have he : ‖u‖/s n z≤R/t n :=
          (div_le_div_of_nonneg_right hU hs.le).trans (div_le_div_of_nonneg_left hR (ht n) hts)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
          (Real.sqrt_nonneg _)
      _=R*((W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))/t n) := by ring
      _≤θ := hRatioSmall.le
  have hA := hRnk (z+ζ) hShiftBulk
  have hB' := hMod (W n) hw z hz ζ hShiftSmall
  change |(finiteRingDensity (W n) (L n) (z+ζ)).toReal-bulkMeanDensityLimit (W n) z|<ε
  refine (abs_sub_le _ (bulkMeanDensityLimit (W n) (z+ζ)) _).trans_lt ?_
  linarith

theorem poisson_unfoldedRingDensity_approximation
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
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ u∈closedBall (0:ℂ) R,
      |(finiteRingDensity (W n) (L n)
        (z+u/(Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z):ℂ))).toReal-
        bulkMeanDensityLimit (W n) z|<ε :=
  singleCut_unfoldedRingDensity_approximation hδ hδ' hc hC hB hLower hUpper W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale) hR hε

/-- The density of the unfolded mean spectral measure relative to planar
area, using the infinite-volume density at the bulk center. -/
noncomputable def unfoldedRingDensity (W L : ℕ) (z u : ℂ) : ℝ :=
  (finiteRingDensity W L
    (z+u/(Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z):ℂ))).toReal/
      bulkMeanDensityLimit W z

theorem singleCut_unfoldedRingDensity_tendstoUniformlyOn
    {δ c C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (hB : 0≤B)
    (hLower : ∀ W : ℕ,0<W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hUpper : ∀ W L : ℕ,0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2),(finiteRingDensity W L z).toReal≤C)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L)
    {R : ℝ} (hR : 0≤R) :
    TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ unfoldedRingDensity (W n) (L n) p.1 p.2)
      (fun _ ↦ 1) atTop (bulk δ×ˢclosedBall (0:ℂ) R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hApp := singleCut_unfoldedRingDensity_approximation hδ hδ' hc hC hB hLower hUpper
    W L hW hL hN hScale hR (mul_pos hε hc)
  filter_upwards [hApp] with n hn p hp
  have hν := hLower (W n) (Nat.succ_le_iff.mp (hW n)) p.1 hp.1
  have hν₀ := hc.trans_le hν
  rw [dist_comm,Real.dist_eq]
  unfold unfoldedRingDensity
  rw [div_sub_one hν₀.ne',abs_div,abs_of_pos hν₀]
  exact (div_lt_iff₀ hν₀).mpr ((hn p.1 hp.1 p.2 hp.2).trans_le
    (mul_le_mul_of_nonneg_left hν hε.le))

theorem poisson_unfoldedRingDensity_tendstoUniformlyOn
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
    TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ unfoldedRingDensity (W n) (L n) p.1 p.2)
      (fun _ ↦ 1) atTop (bulk δ×ˢclosedBall (0:ℂ) R) :=
  singleCut_unfoldedRingDensity_tendstoUniformlyOn hδ hδ' hc hC hB hLower hUpper
    W L hW hL hN (singleCutBandwidthScale_of_poisson hN hScale) hR

end NHBandPoisson
