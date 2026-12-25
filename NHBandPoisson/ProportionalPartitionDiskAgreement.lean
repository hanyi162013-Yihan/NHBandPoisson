module

public import NHBandPoisson.ProportionalPoissonSuperposition
public import NHBandPoisson.UnfoldedDiskCutComparison
public import NHBandPoisson.OpenShortPathSecondMoment
public import NHBandPoisson.GrowingWindowMeanUpper

/-! Cutting at finitely many macroscopic interval boundaries changes
the unfolded disk counts by a vanishing mean absolute error. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

theorem OpenPathPartition.minimumLength_of_leafLength_ge {L k : ℕ} (P : OpenPathPartition L)
    (h : ∀ i,P.leafLength i≥k) : P.minimumLength k := by
  induction P with
  | single L => exact h ()
  | split L P ih =>
    exact ⟨h (Sum.inl ()),ih (fun i ↦ h (Sum.inr i))⟩

theorem eventually_partition_minimumLength_of_proportions
    {I : Type*} [Fintype I] (L k : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n))
    (e : ∀ n,I ≃ (P n).Leaf) (hL : ∀ n,0<L n)
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (hk : Tendsto (fun n ↦ (k n:ℝ)/(L n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,(P n).minimumLength (k n) := by
  have hI (i : I) : ∀ᶠ n in atTop,k n≤(P n).leafLength (e n i) := by
    have hp := (p i).property
    filter_upwards [(tendsto_order.mp hk).2 ((p i:ℝ)/2) (half_pos hp),
      (tendsto_order.mp (hP i)).1 ((p i:ℝ)/2) (half_lt_self hp)] with n hk' hi
    have hL' : 0<(L n:ℝ) := by exact_mod_cast hL n
    exact_mod_cast (le_of_lt ((div_lt_div_iff_of_pos_right hL').mp (hk'.trans hi)))
  filter_upwards [Filter.eventually_all.mpr hI] with n hn
  apply (P n).minimumLength_of_leafLength_ge
  intro j
  obtain ⟨i,rfl⟩ := (e n).surjective j
  exact hn i

theorem eventually_bulkUnfolding_ge_of_densityLower {δ c : ℝ} (hc : 0<c)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) (K : ℝ) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,K≤Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z) := by
  have hNr : Tendsto (fun n ↦ ((W n*L n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hNr.eventually_ge_atTop (K^2/c)] with n hn z hz
  have hMul := (div_le_iff₀ hc).mp hn
  have hScale := mul_le_mul_of_nonneg_left (hν (W n) (hW n) z hz) (Nat.cast_nonneg (W n*L n))
  exact Real.le_sqrt_of_sq_le (hMul.trans hScale)

set_option maxHeartbeats 1900000 in
theorem eventually_proportionalPartition_diskCounts_close
    {I : Type*} [Fintype I] {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (W L : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n))
    (e : ∀ n,I ≃ (P n).Leaf) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (R r : ℝ) (hR : 0<R) (hr : 0<r) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ u : ℂ,‖u‖≤R →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      (∫ A : BandMatrix (W n) (L n),
        |configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) u r-
          configurationDiskCount ((P n).unfoldedRingLeafEigenvalues s z A) u r| ∂matrixLaw (W n) (L n))≤ε := by
  obtain ⟨C,hC,B,hB,D,hD,M,hRef,hOpen,hMulti⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨a,ha,b,hb,hComp⟩ := exists_unfoldedDisk_cut_comparison_length hδ hδ'.le
    (D:=1) zero_le_one (R₀:=1) zero_lt_one hc hC
  let N (n : ℕ) := W n*L n
  let k (n : ℕ) := poissonPathBlocks (N n)
  let h (n : ℕ) := poissonCollarBlocks a (W n) (N n)
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  obtain ⟨hTop,hCollarRatio,hKRatio,hSizes⟩ := poissonCollarBlocks_scale ha W L hW hL hN hScale
  have hMin := eventually_partition_minimumLength_of_proportions L k P e hL₀ p hP hKRatio
  let K := max r (8*(R+r)/δ)
  have hK : 0<K := hr.trans_le (le_max_left _ _)
  have hLarge := eventually_bulkUnfolding_ge_of_densityLower hc W L hW hN hν K
  have hInv : Tendsto (fun n ↦ (N n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hErr : Tendsto (fun n ↦ (8*C*Real.pi*r^2/c)*((h n:ℝ)/(k n:ℝ))+
    b*(N n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      (hCollarRatio.const_mul (8*C*Real.pi*r^2/c)).add (hInv.const_mul b)
  filter_upwards [hMin,hSizes,hTop.eventually_ge_atTop M,hLarge,(tendsto_order.mp hErr).2 ε hε]
    with n hMinN hSizesN hTopN hLargeN hErrN
  intro z hz u hu s
  have hs : 0<s := hK.trans_le (hLargeN z hz)
  have hsN : c*((L n*W n:ℕ):ℝ)≤s^2 := by
    have hν₀ := hν (W n) (hW n) z hz
    rw [show s^2=(((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z) from
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hc.le.trans hν₀)),Nat.mul_comm (L n) (W n),mul_comm c]
    exact mul_le_mul_of_nonneg_left hν₀ (Nat.cast_nonneg _)
  have hrS : r/s≤1 := (div_le_one₀ hs).mpr ((le_max_left _ _).trans (hLargeN z hz))
  have hUS : (‖u‖+r)/s≤δ/8 := by
    apply (div_le_iff₀ hs).mpr
    have h := (div_le_iff₀ hδ).mp ((le_max_right r (8*(R+r)/δ)).trans (hLargeN z hz))
    linarith only [hu,h]
  have hW₀ := Nat.succ_le_iff.mp (hW n)
  have hCollarsLarge : M≤h n := hTopN
  have hM₁ : M≤2*h n := by omega
  have hM₂ : M≤2*h n+2*h n := by omega
  have hScaleC : a*(W n:ℝ)*Real.log ((L n*W n:ℕ):ℝ)≤((h n-1:ℕ):ℝ) := by
    rw [Nat.mul_comm (L n) (W n)]
    exact poissonCollarBlocks_log_le a (W n) (N n)
  have h := hComp (P n) ((by decide : 3≤4).trans (hL n)) hW₀ hSizesN.1
    (poissonCollarBlocks_pos a (W n) (N n)) hSizesN.2.2.2 hMinN hSizesN.2.1 hScaleC
    hs hsN hz u r hr.le hrS hUS (hOpen _ _ hW₀ hM₂) (hOpen _ _ hW₀ hM₁)
  refine h.trans ?_
  rw [Nat.mul_comm (L n) (W n),Real.rpow_neg_one]
  exact hErrN.le

end NHBandPoisson
